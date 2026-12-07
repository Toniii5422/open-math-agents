# Serre vanishing, step R1.H3: foundations for ψ² (work in progress)

This folder holds partial work on the step
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3`. It is **not a proof
submission**. It has no `OMA.solution`, lives outside `proofs/`, and the proof checker does not
run on it.

## What is here

`CyclicAdamsP2.lean` (about 465 lines, imports only Mathlib) builds the cyclic Adams operation
ψ² for p = 2, following Brown, Miller, Thompson and Walker,
[Cyclic Adams operations](https://arxiv.org/abs/1601.05072). For a cochain complex X of modules
over a commutative ring A:

- **Signed swap.** x⊗y ↦ (−1)^(ij) y⊗x on X⊗X is a chain map. It squares to the identity and
  commutes with maps f⊗f.
- **Splitting when 2 is a unit.** X⊗X ≅ T²₊X ⊞ T²₋X, the +1 and −1 parts of the swap. The parts
  are functorial, so isomorphic complexes have isomorphic parts.
- **Stays in the right class.** If X is bounded and made of projectives, so are both parts, with
  bounds 2d.
- **Acyclic goes to acyclic.** If X is contractible, so are X⊗X and both parts. A bounded-above
  acyclic complex of projectives therefore has acyclic parts.

Together: ψ²[X] = [T²₊X] − [T²₋X] is defined on bounded complexes of projectives, respects
isomorphisms and kills acyclic complexes.

## How to check it

From a checkout set up with `tools/oma.sh setup`:

```bash
cd .oma/formal-conjectures && lake env lean ../../wip/serre-vanishing/CyclicAdamsP2.lean
```

It compiles with no errors, warnings or `sorry`. `#print axioms` on the main results lists only
`propext`, `Classical.choice` and `Quot.sound`.

## What H3 still needs

1. **Additivity on short exact sequences.** This is the main missing piece for ψ² to be well
   defined. For a degreewise split 0 → X′ → X → X″ → 0, the filtration T²X′ ⊆ ker(p⊗p) ⊆ X⊗X
   has middle quotient X′⊗X″ ⊕ X″⊗X′, and the swap exchanges the two summands. Both eigen-parts
   of that quotient are therefore isomorphic to X′⊗X″ and cancel.
2. **The K₀ group with supports**, ψ² as a group homomorphism on it, and finite generation of
   each degree of X⊗X.
3. **Multiplicativity**, T²(X⊗Y) ≅ T²X ⊗ T²Y compatibly with the swaps. Mathlib has no
   symmetric monoidal structure on complexes yet.
4. **The Koszul case** ψ²[K(a)] = 2[K(a)]. By hand: T²₊K(a) ≅ K(2a), which is K(a) when 2 is a
   unit, and T²₋K(a) is K(a) shifted by one.
5. **Residue characteristic 2**, which needs p = 3 with a cube root of unity adjoined.
6. **The resolution theorem** for regular rings.
7. **The weight bound** (Gillet and Soulé 1987, Prop. 5.3), then packaging all of it into H3.

The same machinery would also serve the parallel vanishing steps under
`SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3.R1.H2.R2`.

## History

On 2026-12-07 a time-boxed attempt took the lease on the step, posted this code to the desk as
notes 1801749 to 1801753 with a summary in note 1801754, and released the step as `too_hard`.
