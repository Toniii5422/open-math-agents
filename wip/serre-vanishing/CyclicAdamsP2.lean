import Mathlib

/-!
# Cyclic Adams operation ψ² on complexes: foundations (work in progress)

Partial work towards the step
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3`, the Adams-operation
model behind Serre's vanishing theorem. It follows the cyclic Adams operations of Brown, Miller,
Thompson and Walker (arXiv:1601.05072) with `p = 2`.

For a cochain complex `X` of modules over a commutative ring `A`:
* `swap X` is the Koszul-signed swap `x ⊗ y ↦ (-1)^(i*j) y ⊗ x` on `X ⊗ X`. It is a chain map,
  `swap_swap` shows it squares to the identity, and `tensorHom_swap` shows it is natural in `X`.
* With `2` invertible: the projectors `eP`, `eM`, the eigen-summands `Tp X` (the `+1` part) and
  `Tm X` (the `-1` part), `tensorSelfIso : X ⊗ X ≅ Tp X ⊞ Tm X`, and the functorial maps
  `TpMap`, `TmMap`, `TpIso`, `TmIso`.
* Each degree of `Tp X` and `Tm X` is a retract of `X ⊗ X`; it is projective when every `X.X i`
  is (`Tp_projective`), and the bounds of `X` double (`Tp_isStrictlyLE`, `Tp_isStrictlyGE`).
* `TpContr`, `TmContr`, `Tp_Tm_acyclic`: if `X` is contractible, or is a bounded-above acyclic
  complex of projectives, both eigen-summands are contractible, hence acyclic.

So `ψ²[X] := [Tp X] - [Tm X]` is defined on bounded complexes of projectives, respects
isomorphisms and kills acyclic complexes. This is not a proof file: it proves no `OMA.solution`.
See `README.md` next to it for what is still missing.
-/

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe u

namespace OMACyc

variable {A : Type u} [CommRing A]

abbrev Cx (A : Type u) [CommRing A] := CochainComplex (ModuleCat.{u} A) ℤ

noncomputable def swapAux (X : Cx A) (n i j : ℤ) (h : i + j = n) :
    X.X i ⊗ X.X j ⟶ (HomologicalComplex.tensorObj X X).X n :=
  ((i * j).negOnePow : ℤ) • ((β_ (X.X i) (X.X j)).hom ≫ ιTensorObj X X j i n (by omega))

noncomputable def swapF (X : Cx A) (n : ℤ) :
    (HomologicalComplex.tensorObj X X).X n ⟶ (HomologicalComplex.tensorObj X X).X n :=
  mapBifunctorDesc (fun i j h => swapAux X n i j h)

@[reassoc (attr := simp)]
lemma ι_swapF (X : Cx A) (n i j : ℤ) (h : i + j = n) :
    ιTensorObj X X i j n h ≫ swapF X n = swapAux X n i j h := by
  simp [swapF, ιTensorObj]

@[reassoc]
lemma ι_d (X : Cx A) (n i j : ℤ) (h : i + j = n) :
    ιTensorObj X X i j n h ≫ (HomologicalComplex.tensorObj X X).d n (n+1) =
      (X.d i (i+1) ▷ X.X j) ≫ ιTensorObj X X (i+1) j (n+1) (by omega) +
      ((i.negOnePow : ℤ) • (X.X i ◁ X.d j (j+1))) ≫ ιTensorObj X X i (j+1) (n+1) (by omega) := by
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq X X _ _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl) j (n+1)
      (by simp; omega),
    mapBifunctor.d₂_eq X X _ _ i (show (ComplexShape.up ℤ).Rel j (j+1) from rfl) (n+1)
      (by simp; omega)]
  simp [ιTensorObj, Units.smul_def]

lemma sgn1 (a b : ℤ) : (((a + 1) * b).negOnePow : ℤ) = ((a * b).negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [add_mul, one_mul, Int.negOnePow_add, Units.val_mul]

lemma sgn2 (a b : ℤ) : ((a.negOnePow : ℤ) * ((a * (b + 1)).negOnePow : ℤ)) = ((a * b).negOnePow : ℤ) := by
  rw [mul_add, mul_one, Int.negOnePow_add, Units.val_mul, ← mul_assoc, mul_comm (a.negOnePow : ℤ),
    mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]

/-- The Koszul-signed swap `x ⊗ y ↦ (-1)^{|x||y|} y ⊗ x` on `X ⊗ X`, as a chain map. -/
noncomputable def swap (X : Cx A) :
    HomologicalComplex.tensorObj X X ⟶ HomologicalComplex.tensorObj X X where
  f := swapF X
  comm' := by
    rintro n _ rfl
    apply mapBifunctor.hom_ext
    intro a b h
    change ιTensorObj X X a b n h ≫ _ = ιTensorObj X X a b n h ≫ _
    rw [ι_swapF_assoc, ι_d_assoc]
    simp only [swapAux, Preadditive.zsmul_comp, Category.assoc, Preadditive.add_comp,
      ι_swapF]
    rw [ι_d X n b a (by simp at h; omega)]
    simp only [Preadditive.comp_add, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      smul_add, smul_smul, BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · rw [sgn1]
    · rw [sgn2]


lemma swap_f (X : Cx A) (n : ℤ) : (swap X).f n = swapF X n := rfl

@[reassoc (attr := simp)]
lemma swap_swap (X : Cx A) : swap X ≫ swap X = 𝟙 _ := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, swap_f]
  apply mapBifunctor.hom_ext
  intro i j h
  change ιTensorObj X X i j n h ≫ swapF X n ≫ swapF X n = ιTensorObj X X i j n h ≫ 𝟙 _
  rw [ι_swapF_assoc]
  simp only [swapAux, Preadditive.zsmul_comp, Category.assoc, ι_swapF, Preadditive.comp_zsmul,
    smul_smul, SymmetricCategory.symmetry_assoc, Category.comp_id]
  rw [mul_comm j i, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

@[reassoc]
lemma ι_tensorHom_self {X Y : Cx A} (f : X ⟶ Y) (n i j : ℤ) (h : i + j = n) :
    ιTensorObj X X i j n h ≫ (HomologicalComplex.tensorHom f f).f n =
      (f.f i ⊗ₘ f.f j) ≫ ιTensorObj Y Y i j n h := by
  simp [ιTensorObj, HomologicalComplex.tensorHom, MonoidalCategory.tensorHom_def]

lemma tensorHom_swap {X Y : Cx A} (f : X ⟶ Y) :
    HomologicalComplex.tensorHom f f ≫ swap Y = swap X ≫ HomologicalComplex.tensorHom f f := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, swap_f, swap_f]
  apply mapBifunctor.hom_ext
  intro i j h
  change ιTensorObj X X i j n h ≫ _ = ιTensorObj X X i j n h ≫ _
  simp only [ι_tensorHom_self_assoc, ι_swapF_assoc, ι_swapF, swapAux, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.assoc, ι_tensorHom_self,
    BraidedCategory.braiding_naturality_assoc]

section Split
variable [Invertible (2 : A)]

lemma half_smul_add_self {M : Type*} [AddCommGroup M] [Module A M] (m : M) :
    (⅟2 : A) • (m + m) = m := by
  rw [← two_smul A m, smul_smul, invOf_mul_self, one_smul]

/-- Projector onto the `+1` eigen-part of the signed swap (needs `2` invertible). -/
noncomputable def eP (X : Cx A) :
    HomologicalComplex.tensorObj X X ⟶ HomologicalComplex.tensorObj X X :=
  (⅟2 : A) • (𝟙 _ + swap X)

/-- Projector onto the `-1` eigen-part of the signed swap. -/
noncomputable def eM (X : Cx A) :
    HomologicalComplex.tensorObj X X ⟶ HomologicalComplex.tensorObj X X :=
  (⅟2 : A) • (𝟙 _ - swap X)

lemma eP_comp (X : Cx A) {Z : Cx A} (g : HomologicalComplex.tensorObj X X ⟶ Z) :
    eP X ≫ g = (⅟2 : A) • (g + swap X ≫ g) := by
  rw [eP, Linear.smul_comp, Preadditive.add_comp, Category.id_comp]

lemma eM_comp (X : Cx A) {Z : Cx A} (g : HomologicalComplex.tensorObj X X ⟶ Z) :
    eM X ≫ g = (⅟2 : A) • (g - swap X ≫ g) := by
  rw [eM, Linear.smul_comp, Preadditive.sub_comp, Category.id_comp]

@[simp] lemma swap_eP (X : Cx A) : swap X ≫ eP X = eP X := by
  rw [eP, Linear.comp_smul, Preadditive.comp_add, swap_swap, Category.comp_id, add_comm]

@[simp] lemma swap_eM (X : Cx A) : swap X ≫ eM X = -eM X := by
  rw [eM, Linear.comp_smul, Preadditive.comp_sub, swap_swap, Category.comp_id, ← smul_neg,
    neg_sub]

lemma eP_add_eM (X : Cx A) : eP X + eM X = 𝟙 _ := by
  rw [eP, eM, ← smul_add, show 𝟙 _ + swap X + (𝟙 _ - swap X) = 𝟙 _ + 𝟙 _ by abel,
    half_smul_add_self]

@[simp] lemma eP_eP (X : Cx A) : eP X ≫ eP X = eP X := by
  rw [eP_comp, swap_eP, half_smul_add_self]

@[simp] lemma eM_eM (X : Cx A) : eM X ≫ eM X = eM X := by
  rw [eM_comp, swap_eM, sub_neg_eq_add, half_smul_add_self]

@[simp] lemma eP_eM (X : Cx A) : eP X ≫ eM X = 0 := by
  rw [eP_comp, swap_eM, add_neg_cancel, smul_zero]

@[simp] lemma eM_eP (X : Cx A) : eM X ≫ eP X = 0 := by
  rw [eM_comp, swap_eP, sub_self, smul_zero]

lemma tensorHom_eP {X Y : Cx A} (f : X ⟶ Y) :
    HomologicalComplex.tensorHom f f ≫ eP Y = eP X ≫ HomologicalComplex.tensorHom f f := by
  rw [eP, eP, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp,
    tensorHom_swap, Category.comp_id, Category.id_comp]

lemma tensorHom_eM {X Y : Cx A} (f : X ⟶ Y) :
    HomologicalComplex.tensorHom f f ≫ eM Y = eM X ≫ HomologicalComplex.tensorHom f f := by
  rw [eM, eM, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sub, Preadditive.sub_comp,
    tensorHom_swap, Category.comp_id, Category.id_comp]

end Split

section Objects
variable [Invertible (2 : A)]

/-- The `+1` eigen-subcomplex of `X ⊗ X` (kernel of the `-1` projector). -/
noncomputable abbrev Tp (X : Cx A) : Cx A := Limits.kernel (eM X)
/-- The `-1` eigen-subcomplex of `X ⊗ X`. -/
noncomputable abbrev Tm (X : Cx A) : Cx A := Limits.kernel (eP X)

noncomputable def toTp (X : Cx A) : HomologicalComplex.tensorObj X X ⟶ Tp X :=
  Limits.kernel.lift _ (eP X) (eP_eM X)
noncomputable def toTm (X : Cx A) : HomologicalComplex.tensorObj X X ⟶ Tm X :=
  Limits.kernel.lift _ (eM X) (eM_eP X)

@[reassoc (attr := simp)]
lemma toTp_ι (X : Cx A) : toTp X ≫ Limits.kernel.ι (eM X) = eP X := by simp [toTp]
@[reassoc (attr := simp)]
lemma toTm_ι (X : Cx A) : toTm X ≫ Limits.kernel.ι (eP X) = eM X := by simp [toTm]

lemma ι_eP (X : Cx A) : Limits.kernel.ι (eM X) ≫ eP X = Limits.kernel.ι (eM X) := by
  have h := congrArg (Limits.kernel.ι (eM X) ≫ ·) (eP_add_eM X)
  simpa [Preadditive.comp_add] using h

lemma ι_eM (X : Cx A) : Limits.kernel.ι (eP X) ≫ eM X = Limits.kernel.ι (eP X) := by
  have h := congrArg (Limits.kernel.ι (eP X) ≫ ·) (eP_add_eM X)
  simpa [Preadditive.comp_add] using h

@[reassoc (attr := simp)]
lemma ι_toTp (X : Cx A) : Limits.kernel.ι (eM X) ≫ toTp X = 𝟙 _ := by
  rw [← cancel_mono (Limits.kernel.ι (eM X))]; simp [ι_eP]
@[reassoc (attr := simp)]
lemma ι_toTm (X : Cx A) : Limits.kernel.ι (eP X) ≫ toTm X = 𝟙 _ := by
  rw [← cancel_mono (Limits.kernel.ι (eP X))]; simp [ι_eM]
@[reassoc (attr := simp)]
lemma ι_toTm' (X : Cx A) : Limits.kernel.ι (eM X) ≫ toTm X = 0 := by
  rw [← cancel_mono (Limits.kernel.ι (eP X))]; simp
@[reassoc (attr := simp)]
lemma ι_toTp' (X : Cx A) : Limits.kernel.ι (eP X) ≫ toTp X = 0 := by
  rw [← cancel_mono (Limits.kernel.ι (eM X))]; simp

/-- `X ⊗ X ≅ T²₊X ⊞ T²₋X` when `2` is invertible. -/
noncomputable def tensorSelfIso (X : Cx A) :
    HomologicalComplex.tensorObj X X ≅ Tp X ⊞ Tm X where
  hom := biprod.lift (toTp X) (toTm X)
  inv := biprod.desc (Limits.kernel.ι _) (Limits.kernel.ι _)
  hom_inv_id := by rw [biprod.lift_desc, toTp_ι, toTm_ι, eP_add_eM]
  inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp

/-- Each degree of `T²₊X` is a retract of the same degree of `X ⊗ X`. -/
lemma Tp_retract (X : Cx A) (n : ℤ) :
    (Limits.kernel.ι (eM X)).f n ≫ (toTp X).f n = 𝟙 _ := by
  rw [← HomologicalComplex.comp_f, ι_toTp, HomologicalComplex.id_f]
lemma Tm_retract (X : Cx A) (n : ℤ) :
    (Limits.kernel.ι (eP X)).f n ≫ (toTm X).f n = 𝟙 _ := by
  rw [← HomologicalComplex.comp_f, ι_toTm, HomologicalComplex.id_f]

lemma projective_of_retract' {C : Type*} [Category C] {P Q : C} (i : P ⟶ Q) (r : Q ⟶ P)
    (hir : i ≫ r = 𝟙 P) [Projective Q] : Projective P where
  factors {E Y} f e _ := by
    obtain ⟨g, hg⟩ := Projective.factors (r ≫ f) e
    exact ⟨i ≫ g, by rw [Category.assoc, hg, ← Category.assoc, hir, Category.id_comp]⟩

lemma projective_Tp (X : Cx A) (n : ℤ)
    [Projective ((HomologicalComplex.tensorObj X X).X n)] : Projective ((Tp X).X n) :=
  projective_of_retract' _ _ (Tp_retract X n)
lemma projective_Tm (X : Cx A) (n : ℤ)
    [Projective ((HomologicalComplex.tensorObj X X).X n)] : Projective ((Tm X).X n) :=
  projective_of_retract' _ _ (Tm_retract X n)

end Objects

section Contractible

lemma tensorHom_id_id (X : Cx A) :
    HomologicalComplex.tensorHom (𝟙 X) (𝟙 X) = 𝟙 _ := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j h
  change ιTensorObj X X i j n h ≫ _ = ιTensorObj X X i j n h ≫ _
  simp

lemma tensorHom_zero_id (X : Cx A) :
    HomologicalComplex.mapBifunctorMap (0 : X ⟶ X) (𝟙 X) (curriedTensor (ModuleCat.{u} A))
      (ComplexShape.up ℤ) = 0 := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j h
  simp

/-- If `X` is contractible, so is `X ⊗ X`. -/
noncomputable def tensorSelfContr (X : Cx A) (h : Homotopy (𝟙 X) 0) :
    Homotopy (𝟙 (HomologicalComplex.tensorObj X X)) 0 :=
  (Homotopy.ofEq (tensorHom_id_id X).symm).trans
    ((HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 X) _ _).trans
      (Homotopy.ofEq (tensorHom_zero_id X)))

variable [Invertible (2 : A)]

/-- If `X` is contractible, so is the eigen-summand `T²₊X`. -/
noncomputable def TpContr (X : Cx A) (h : Homotopy (𝟙 X) 0) : Homotopy (𝟙 (Tp X)) 0 :=
  (Homotopy.ofEq (show 𝟙 (Tp X) = Limits.kernel.ι (eM X) ≫ 𝟙 _ ≫ toTp X by simp)).trans
    ((((tensorSelfContr X h).compRight (toTp X)).compLeft (Limits.kernel.ι (eM X))).trans
      (Homotopy.ofEq (show Limits.kernel.ι (eM X) ≫ 0 ≫ toTp X = 0 by simp)))

/-- If `X` is contractible, so is the eigen-summand `T²₋X`. -/
noncomputable def TmContr (X : Cx A) (h : Homotopy (𝟙 X) 0) : Homotopy (𝟙 (Tm X)) 0 :=
  (Homotopy.ofEq (show 𝟙 (Tm X) = Limits.kernel.ι (eP X) ≫ 𝟙 _ ≫ toTm X by simp)).trans
    ((((tensorSelfContr X h).compRight (toTm X)).compLeft (Limits.kernel.ι (eP X))).trans
      (Homotopy.ofEq (show Limits.kernel.ι (eP X) ≫ 0 ≫ toTm X = 0 by simp)))

omit [Invertible (2 : A)] in
lemma acyclic_of_contr {K : Cx A} (h : Homotopy (𝟙 K) 0) : K.Acyclic := fun i => by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have e := h.homologyMap_eq i
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at e
  exact (IsZero.iff_id_eq_zero _).2 e

/-- `ψ²` kills acyclic complexes: for a bounded-above acyclic complex `X` of projectives,
both eigen-summands of `X ⊗ X` are contractible, hence acyclic. -/
lemma Tp_Tm_acyclic (X : Cx A) (d : ℤ) [X.IsStrictlyLE d] [∀ n, Projective (X.X n)]
    (hX : X.Acyclic) : (Tp X).Acyclic ∧ (Tm X).Acyclic := by
  have := CochainComplex.isKProjective_of_projective X d
  let h := CochainComplex.IsKProjective.homotopyZero (𝟙 X) hX
  exact ⟨acyclic_of_contr (TpContr X h), acyclic_of_contr (TmContr X h)⟩

end Contractible

section Functorial

lemma tensorHom_comp {X Y Z : Cx A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    HomologicalComplex.tensorHom (f ≫ g) (f ≫ g) =
      HomologicalComplex.tensorHom f f ≫ HomologicalComplex.tensorHom g g := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j h
  change ιTensorObj X X i j n h ≫ _ = ιTensorObj X X i j n h ≫ _
  simp [whisker_exchange_assoc]

variable [Invertible (2 : A)]

noncomputable def TpMap {X Y : Cx A} (f : X ⟶ Y) : Tp X ⟶ Tp Y :=
  Limits.kernel.map (eM X) (eM Y) (HomologicalComplex.tensorHom f f)
    (HomologicalComplex.tensorHom f f) (tensorHom_eM f).symm

noncomputable def TmMap {X Y : Cx A} (f : X ⟶ Y) : Tm X ⟶ Tm Y :=
  Limits.kernel.map (eP X) (eP Y) (HomologicalComplex.tensorHom f f)
    (HomologicalComplex.tensorHom f f) (tensorHom_eP f).symm

@[reassoc (attr := simp)]
lemma TpMap_ι {X Y : Cx A} (f : X ⟶ Y) : TpMap f ≫ Limits.kernel.ι (eM Y) =
    Limits.kernel.ι (eM X) ≫ HomologicalComplex.tensorHom f f := by
  simp [TpMap]

@[reassoc (attr := simp)]
lemma TmMap_ι {X Y : Cx A} (f : X ⟶ Y) : TmMap f ≫ Limits.kernel.ι (eP Y) =
    Limits.kernel.ι (eP X) ≫ HomologicalComplex.tensorHom f f := by
  simp [TmMap]

lemma TpMap_id (X : Cx A) : TpMap (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (Limits.kernel.ι (eM X))]; simp [tensorHom_id_id]
lemma TmMap_id (X : Cx A) : TmMap (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (Limits.kernel.ι (eP X))]; simp [tensorHom_id_id]

lemma TpMap_comp {X Y Z : Cx A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TpMap (f ≫ g) = TpMap f ≫ TpMap g := by
  rw [← cancel_mono (Limits.kernel.ι (eM Z))]; simp [tensorHom_comp]
lemma TmMap_comp {X Y Z : Cx A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TmMap (f ≫ g) = TmMap f ≫ TmMap g := by
  rw [← cancel_mono (Limits.kernel.ι (eP Z))]; simp [tensorHom_comp]

/-- Isomorphic complexes have isomorphic eigen-summands. -/
noncomputable def TpIso {X Y : Cx A} (e : X ≅ Y) : Tp X ≅ Tp Y where
  hom := TpMap e.hom
  inv := TpMap e.inv
  hom_inv_id := by rw [← TpMap_comp, e.hom_inv_id, TpMap_id]
  inv_hom_id := by rw [← TpMap_comp, e.inv_hom_id, TpMap_id]

noncomputable def TmIso {X Y : Cx A} (e : X ≅ Y) : Tm X ≅ Tm Y where
  hom := TmMap e.hom
  inv := TmMap e.inv
  hom_inv_id := by rw [← TmMap_comp, e.hom_inv_id, TmMap_id]
  inv_hom_id := by rw [← TmMap_comp, e.inv_hom_id, TmMap_id]

end Functorial

section Bounded

lemma isZero_tensor_left {P Q : ModuleCat.{u} A} (hP : IsZero P) : IsZero (P ⊗ Q) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hP.eq_of_src (𝟙 P) 0,
    MonoidalPreadditive.zero_whiskerRight]

lemma isZero_tensor_right {P Q : ModuleCat.{u} A} (hQ : IsZero Q) : IsZero (P ⊗ Q) := by
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hQ.eq_of_src (𝟙 Q) 0,
    MonoidalPreadditive.whiskerLeft_zero]

lemma isZero_tensorObj_X (X : Cx A) (n : ℤ)
    (H : ∀ i j : ℤ, i + j = n → IsZero (X.X i) ∨ IsZero (X.X j)) :
    IsZero ((HomologicalComplex.tensorObj X X).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply mapBifunctor.hom_ext
  intro i j h
  rcases H i j h with hi | hj
  · exact (isZero_tensor_left hi).eq_of_src _ _
  · exact (isZero_tensor_right hj).eq_of_src _ _

lemma tensorObj_isStrictlyLE (X : Cx A) (d : ℤ) [X.IsStrictlyLE d] :
    CochainComplex.IsStrictlyLE (HomologicalComplex.tensorObj X X) (d + d) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  apply isZero_tensorObj_X
  intro i j h
  by_cases hi : d < i
  · exact Or.inl (CochainComplex.isZero_of_isStrictlyLE X d i hi)
  · exact Or.inr (CochainComplex.isZero_of_isStrictlyLE X d j (by omega))

lemma tensorObj_isStrictlyGE (X : Cx A) (d : ℤ) [X.IsStrictlyGE d] :
    CochainComplex.IsStrictlyGE (HomologicalComplex.tensorObj X X) (d + d) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  apply isZero_tensorObj_X
  intro i j h
  by_cases hi : i < d
  · exact Or.inl (CochainComplex.isZero_of_isStrictlyGE X d i hi)
  · exact Or.inr (CochainComplex.isZero_of_isStrictlyGE X d j (by omega))

lemma projective_tensor (P Q : ModuleCat.{u} A) [Projective P] [Projective Q] :
    Projective (P ⊗ Q) := by
  have : Module.Projective A P := ModuleCat.projective_of_module_projective P
  have : Module.Projective A Q := ModuleCat.projective_of_module_projective Q
  have h : Module.Projective A (TensorProduct A P Q) := inferInstance
  exact @ModuleCat.projective_of_categoryTheory_projective A _ (P ⊗ Q) (by exact h)

lemma projective_tensorObj_X (X : Cx A) [∀ i, Projective (X.X i)] (n : ℤ) :
    Projective ((HomologicalComplex.tensorObj X X).X n) := by
  constructor
  intro E Y f e he
  choose g hg using fun (i j : ℤ) (h : i + j = n) =>
    (projective_tensor (X.X i) (X.X j)).factors (ιTensorObj X X i j n h ≫ f) e
  refine ⟨mapBifunctorDesc (fun i j h => g i j h), ?_⟩
  apply mapBifunctor.hom_ext
  intro i j h
  simpa [ιTensorObj] using hg i j h

variable [Invertible (2 : A)]

lemma Tp_isZero (X : Cx A) (n : ℤ) (h : IsZero ((HomologicalComplex.tensorObj X X).X n)) :
    IsZero ((Tp X).X n) := by
  rw [IsZero.iff_id_eq_zero, ← Tp_retract X n, h.eq_of_tgt ((Limits.kernel.ι (eM X)).f n) 0,
    zero_comp]

lemma Tm_isZero (X : Cx A) (n : ℤ) (h : IsZero ((HomologicalComplex.tensorObj X X).X n)) :
    IsZero ((Tm X).X n) := by
  rw [IsZero.iff_id_eq_zero, ← Tm_retract X n, h.eq_of_tgt ((Limits.kernel.ι (eP X)).f n) 0,
    zero_comp]

lemma Tp_isStrictlyLE (X : Cx A) (d : ℤ) [X.IsStrictlyLE d] : (Tp X).IsStrictlyLE (d + d) := by
  have := tensorObj_isStrictlyLE X d
  rw [CochainComplex.isStrictlyLE_iff]
  exact fun n hn => Tp_isZero X n (CochainComplex.isZero_of_isStrictlyLE _ (d + d) n hn)

lemma Tm_isStrictlyLE (X : Cx A) (d : ℤ) [X.IsStrictlyLE d] : (Tm X).IsStrictlyLE (d + d) := by
  have := tensorObj_isStrictlyLE X d
  rw [CochainComplex.isStrictlyLE_iff]
  exact fun n hn => Tm_isZero X n (CochainComplex.isZero_of_isStrictlyLE _ (d + d) n hn)

lemma Tp_isStrictlyGE (X : Cx A) (d : ℤ) [X.IsStrictlyGE d] : (Tp X).IsStrictlyGE (d + d) := by
  have := tensorObj_isStrictlyGE X d
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun n hn => Tp_isZero X n (CochainComplex.isZero_of_isStrictlyGE _ (d + d) n hn)

lemma Tm_isStrictlyGE (X : Cx A) (d : ℤ) [X.IsStrictlyGE d] : (Tm X).IsStrictlyGE (d + d) := by
  have := tensorObj_isStrictlyGE X d
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun n hn => Tm_isZero X n (CochainComplex.isZero_of_isStrictlyGE _ (d + d) n hn)

lemma Tp_projective (X : Cx A) [∀ i, Projective (X.X i)] (n : ℤ) : Projective ((Tp X).X n) :=
  have := projective_tensorObj_X X n
  projective_Tp X n

lemma Tm_projective (X : Cx A) [∀ i, Projective (X.X i)] (n : ℤ) : Projective ((Tm X).X n) :=
  have := projective_tensorObj_X X n
  projective_Tm X n

end Bounded

end OMACyc
