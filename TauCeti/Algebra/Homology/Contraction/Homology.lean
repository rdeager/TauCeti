/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.Contraction.Basic
public import TauCeti.Algebra.Homology.Split

/-!
# Contractions onto the cohomology

Let `K` be a cochain complex in an abelian category whose cycles split off its terms and whose
cohomology splits off its cycles. This holds if the cohomology and the boundaries of `K` are
projective. Then `K` has a special contraction onto the complex of its cohomology objects with zero
differential, whose inclusion induces the identity on cohomology.

## Main results

* `CochainComplex.exists_specialContraction_homologyComplex`: the contraction onto the cohomology of
  a split complex.
* `CochainComplex.exists_specialContraction_homologyComplex_of_projective`: the case of projective
  cohomology and boundaries.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

/-- **Contraction onto the cohomology.** If the cycles of `K` split off its terms and the cohomology
splits off the cycles, `K` has a special contraction onto its cohomology with zero differential. Its
inclusion is `HomologicalComplex.fromHomologyComplex`, which induces the identity on cohomology. -/
theorem exists_specialContraction_homologyComplex [∀ i, IsSplitMono (K.iCycles i)]
    [∀ i, IsSplitEpi (K.homologyπ i)] :
    ∃ c : TauCeti.SpecialContraction K K.homologyComplex, c.incl = K.fromHomologyComplex := by
  -- In a complex with zero differential the cycles are the terms and the cohomology.
  have (i : ℤ) : IsSplitMono (K.homologyComplex.iCycles i) :=
    have := K.homologyComplex.isIso_iCycles i ((ComplexShape.up ℤ).next i) rfl (by simp)
    IsSplitMono.of_iso _
  have (i : ℤ) : IsSplitEpi (K.homologyComplex.homologyπ i) :=
    have := K.homologyComplex.isIso_homologyπ ((ComplexShape.up ℤ).prev i) i rfl (by simp)
    IsSplitEpi.of_iso _
  let e := HomotopyEquiv.ofQuasiIso K.fromHomologyComplex
  -- Homotopic maps between complexes with zero differentials are equal.
  have he : e.hom ≫ e.inv = 𝟙 _ := by
    ext i
    simpa [dNext, prevD] using e.homotopyHomInvId.comm i
  exact ⟨(TauCeti.Contraction.ofHomotopyEquiv e he).normalize, by simp [e]⟩

/-- A cochain complex with projective cohomology and boundaries has a special contraction onto its
cohomology. -/
theorem exists_specialContraction_homologyComplex_of_projective [∀ i, Projective (K.homology i)]
    [∀ i, Projective (kernel (K.homologyπ i))] :
    ∃ c : TauCeti.SpecialContraction K K.homologyComplex, c.incl = K.fromHomologyComplex := by
  have (i : ℤ) : IsSplitMono (K.iCycles i) :=
    K.isSplitMono_iCycles_of_projective_kernel_homologyπ (j := i + 1) (by simp)
  exact K.exists_specialContraction_homologyComplex

end CochainComplex
