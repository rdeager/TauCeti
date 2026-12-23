/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential

/-!
# Complexes of projectives with zero differential

A cochain complex of projective objects with zero differential is K-projective. Unlike
`CochainComplex.isKProjective_of_projective`, this needs no bound on the complex.

## Main results

* `CochainComplex.isKProjective_graded`: K-projectivity of `HomologicalComplex.graded`.
-/

public section

open CategoryTheory

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- A complex of projective objects with zero differential, bounded or not, is K-projective. -/
instance isKProjective_graded (X : ℤ → C) [∀ n, Projective (X n)] :
    IsKProjective (HomologicalComplex.graded (.up ℤ) X) where
  nonempty_homotopy_zero {L} f hL := by
    -- Each component lands in the boundaries and lifts independently.
    have hf (n : ℤ) : f.f n ≫ L.d n (n + 1) = 0 := by simp [f.comm]
    have hex (n : ℤ) : (L.sc' (n - 1) n (n + 1)).Exact :=
      (L.exactAt_iff' _ _ _ (by simp) (by simp)).1 (hL n)
    let h (n : ℤ) : X n ⟶ L.X (n - 1) := (hex n).liftFromProjective (f.f n) (hf n)
    have hh (n : ℤ) : h n ≫ L.d (n - 1) n = f.f n := (hex n).liftFromProjective_comp _ _
    refine ⟨⟨fun i j ↦ if hij : j + 1 = i then h i ≫ (L.XIsoOfEq (by lia)).hom else 0,
      fun i j hij ↦ dite_eq_right hij, fun n ↦ ?_⟩⟩
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
    simp [hh]

end CochainComplex
