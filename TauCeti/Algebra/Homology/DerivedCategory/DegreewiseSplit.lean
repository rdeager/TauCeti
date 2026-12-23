/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The derived triangle of a degreewise split short exact sequence

A choice of splittings in each degree gives a connecting map on cochain complexes.
The triangle with this map as its third arrow is distinguished in the derived category.
-/

public section

open CategoryTheory Pretriangulated HomologicalComplex CochainComplex

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The triangle of a short exact sequence of cochain complexes that is split in each degree is
distinguished in the derived category. -/
theorem mapTriangle_triangleOfDegreewiseSplit_distinguished
    (S : ShortComplex (CochainComplex C ℤ)) (σ : ∀ n, (S.map (eval C _ n)).Splitting) :
    Q.mapTriangle.obj (triangleOfDegreewiseSplit S σ) ∈ distTriang _ := by
  rw [rotate_distinguished_triangle, rotate_distinguished_triangle]
  exact isomorphic_distinguished _ (mappingCone_triangle_distinguished _) _
    ((rotate _).mapIso (Q.mapTriangleRotateIso.app _) ≪≫ Q.mapTriangleRotateIso.app _ ≪≫
      Q.mapTriangle.mapIso (triangleOfDegreewiseSplitRotateRotateIso S σ))

end DerivedCategory
