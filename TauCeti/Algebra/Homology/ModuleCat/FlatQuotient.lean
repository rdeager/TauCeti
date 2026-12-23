/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical

import TauCeti.RingTheory.Flat.Extensions

/-!
# Homology of a complex of modules whose next cokernel is flat

Let `R` be a commutative ring, with no reducedness or Noetherian hypothesis, and `K` a complex of
`R`-modules. Fix a degree `i` with previous degree `i'` and next degree `j`, and suppose that
`K.X j` and the cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat. Then:

* the base-change comparison from `S ⊗_R H_i(K)` to `H_i(S ⊗_R K)` is bijective for every
  `R`-algebra `S` (`HomologicalComplex.homologyBaseChange_bijective_of_flat_quotient`);
* if moreover `K.X i` is flat and the differential into degree `i` is zero, `H_i(K)` is flat
  (`HomologicalComplex.flat_homology_prev_of_flat_quotient`);
* if `H_i(K)` is flat, so is the cokernel `K.X i ⧸ range d` of the differential into degree `i`
  (`HomologicalComplex.flat_quotient_range_of_flat_homology`).

The last statement starts a descending induction. In a bounded above cochain complex whose terms
and cohomology are flat in all degrees `> i`, the cokernel of the differential into degree `i + 1`
is flat, so `Hⁱ` commutes with every base change
(`CochainComplex.homologyBaseChange_bijective_of_flat_homology`). In particular the cohomology of a
bounded above complex of flat modules commutes with every base change if it is flat. Boundedness
cannot be dropped: the unbounded complex with all terms `ℤ ⧸ 4` and all differentials
multiplication by `2` is acyclic over `ℤ ⧸ 4`, and its base change to `ℤ ⧸ 2` has zero
differentials.

These are `LinearMap.homologyBaseChange_bijective` and `LinearMap.flat_homology` for a complex in
`ModuleCat R`, whose base change is taken with `ModuleCat.extendScalars`, after identifying
homology with kernels modulo images (`HomologicalComplex.homologyLinearEquiv`,
`HomologicalComplex.homologyExtendScalarsLinearEquiv`). Both Grauert's theorem
(`TauCeti.Algebra.Homology.ModuleCat.Grauert`) and fibre vanishing
(`TauCeti.Algebra.Homology.ModuleCat.FiberVanishing`) apply them, once they have shown that the
cokernel is flat.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

noncomputable section

open CategoryTheory Limits Module TensorProduct

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)

variable {i' i j : ι} (hi' : c.prev i = i') (hij : c.next i = j)

include hi' hij

/-- **Homology commutes with base change when the next cokernel is flat.** If `K.X j` and the
cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat, then for every
`R`-algebra `S` the homology base-change comparison in degree `i` is bijective. -/
theorem homologyBaseChange_bijective_of_flat_quotient [Module.Flat R (K.X j)]
    [Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom)] (S : Type u) [CommRing S]
    [Algebra R S] :
    Function.Bijective (K.homologyBaseChange hi' hij S) :=
  (K.homologyBaseChange_bijective_iff hi' hij S).2
    (LinearMap.homologyBaseChange_bijective S K.hom_d_comp_hom_d)

/-- **Homology is flat when it is a kernel and the next cokernel is flat.** If `K.X i`, `K.X j`
and the cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat and the
differential into degree `i` is zero, then the homology of `K` in degree `i`, the kernel of `d`, is
flat. -/
theorem flat_homology_prev_of_flat_quotient (hd : K.d i' i = 0) [Module.Flat R (K.X i)]
    [Module.Flat R (K.X j)] [Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom)] :
    Module.Flat R (K.homology i) := by
  let e := K.homologyLinearEquiv hi' hij
  -- The homology in degree `i` sits in `0 → H_i → K.X i → range d → 0`, where `range d` is flat as
  -- a submodule of the flat module `K.X j` with flat quotient.
  have := (LinearMap.range (K.d i j).hom).flat_of_flat_quotient
  have : Module.Flat R (K.X i ⧸ LinearMap.range (K.d i' i).hom) :=
    Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp [hd]))
  have := LinearMap.flat_homology (K.hom_d_comp_hom_d (i := i') (j := i) (k := j))
  exact Module.Flat.of_linearEquiv e

/-- **Flat cokernels propagate against the differential through flat homology.** If the homology
`H_i(K)`, the term `K.X j` and the cokernel `K.X j ⧸ range d` of `d : K.X i → K.X j` are flat, then
so is the cokernel `K.X i ⧸ range d` of the differential into degree `i`. The term `K.X i` need not
be flat. -/
theorem flat_quotient_range_of_flat_homology [Module.Flat R (K.homology i)]
    [Module.Flat R (K.X j)] [Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom)] :
    Module.Flat R (K.X i ⧸ LinearMap.range (K.d i' i).hom) := by
  -- The cokernel sits in `0 → H_i → K.X i ⧸ range d → range d → 0`, and `range d ⊆ K.X j` is flat.
  have := (LinearMap.range (K.d i j).hom).flat_of_flat_quotient
  have hd := K.hom_d_comp_hom_d (i := i') (j := i) (k := j)
  have := Module.Flat.of_linearEquiv (K.homologyLinearEquiv hi' hij).symm
  exact Function.Exact.flat_of_injective_of_surjective
    (LinearMap.exact_subtype_quotientRangeToRange hd) (Submodule.injective_subtype _)
    (LinearMap.quotientRangeToRange_surjective hd)

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- In a bounded above cochain complex whose terms in degrees `> j` and cohomology in degrees `≥ j`
are flat, the cokernel of the differential into degree `j` is flat. -/
theorem flat_quotient_range_of_flat_homology (n : ℤ) [K.IsStrictlyLE n] {i j : ℤ}
    (hij : i + 1 = j) (hX : ∀ k > j, Module.Flat R (K.X k))
    (hH : ∀ k ≥ j, Module.Flat R (K.homology k)) :
    Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom) := by
  obtain rfl : i = j - 1 := by omega
  suffices ∀ m ≤ max j (n + 1), j ≤ m →
      Module.Flat R (K.X m ⧸ LinearMap.range (K.d (m - 1) m).hom) from
    this j (le_max_left _ _) le_rfl
  intro m hm
  induction m, hm using Int.leInductionDown with
  | base =>
    have : Subsingleton (K.X (max j (n + 1))) := ModuleCat.subsingleton_of_isZero
      (K.isZero_of_isStrictlyLE n _ (by omega))
    exact fun _ ↦ inferInstance
  | pred m _ ih =>
    intro hjm
    have := ih (by omega)
    have := hX m (by omega)
    have := hH (m - 1) hjm
    exact HomologicalComplex.flat_quotient_range_of_flat_homology K (j := m) (by simp) (by simp)

/-- **Base change of flat cohomology.** Let `K` be a bounded above cochain complex of `R`-modules.
If the terms and the cohomology of `K` are flat in all degrees `> i`, then for every `R`-algebra `S`
the base-change comparison `S ⊗_R Hⁱ(K) → Hⁱ(S ⊗_R K)` is bijective. Nothing is assumed about the
terms and the cohomology in degrees `≤ i`. -/
theorem homologyBaseChange_bijective_of_flat_homology (n : ℤ) [K.IsStrictlyLE n] {h i j : ℤ}
    (hh : (ComplexShape.up ℤ).prev i = h) (hj : (ComplexShape.up ℤ).next i = j)
    (hX : ∀ k > i, Module.Flat R (K.X k)) (hH : ∀ k > i, Module.Flat R (K.homology k))
    (S : Type u) [CommRing S] [Algebra R S] :
    Function.Bijective (K.homologyBaseChange hh hj S) := by
  obtain rfl : i + 1 = j := by simpa using hj
  have := hX (i + 1) (by omega)
  have := K.flat_quotient_range_of_flat_homology n (i := i) rfl (fun k hk ↦ hX k (by omega))
    (fun k hk ↦ hH k (by omega))
  exact K.homologyBaseChange_bijective_of_flat_quotient hh hj S

end CochainComplex
