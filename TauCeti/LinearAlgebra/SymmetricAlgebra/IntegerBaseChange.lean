/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.IntegerGrading

/-!
# Base change of integer-graded symmetric powers

The canonical scalar extension of a symmetric algebra identifies its homogeneous pieces in
every integer degree, including the zero pieces in negative degrees. This is the coefficient
comparison for base change of the strands of a Koszul complex.
-/

public noncomputable section

open scoped TensorProduct
open SymmetricAlgebra

namespace TauCeti.SymmetricAlgebra

variable {R : Type*} [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]
  (M : Type*) [AddCommMonoid M] [Module R M]

/-- Base change of the symmetric algebra preserves the integer grading. -/
theorem map_scalarTensorBialgEquiv_baseChange_integerPiece (d : ℤ) :
    ((integerPiece R M d).baseChange S).map
        (scalarTensorBialgEquiv (k := R) (K := S)).toAlgEquiv.toLinearMap =
      integerPiece S (S ⊗[R] M) d := by
  obtain hd | hd := lt_or_ge d 0
  · simp [integerPiece, Graded.extendByZero_of_neg _ hd]
  · lift d to ℕ using hd
    rw [integerPiece_natCast, integerPiece_natCast,
      map_scalarTensorBialgEquiv_baseChange_homogeneousSubmodule]

/-- The canonical identification of the base change of an integer-graded symmetric power. -/
def integerPieceBaseChangeEquiv (d : ℤ) :
    S ⊗[R] integerPiece R M d ≃ₗ[S] integerPiece S (S ⊗[R] M) d :=
  LinearEquiv.ofBijective _ (DirectSum.toBaseChange_bijective (integerPiece R M) d) ≪≫ₗ
    (scalarTensorBialgEquiv (k := R) (K := S)).toAlgEquiv.toLinearEquiv.ofSubmodules _ _
      (map_scalarTensorBialgEquiv_baseChange_integerPiece S M d)

/-- The comparison on each piece agrees with scalar extension on the whole symmetric algebra. -/
@[simp]
theorem coe_integerPieceBaseChangeEquiv_tmul (d : ℤ) (s : S) (x : integerPiece R M d) :
    (integerPieceBaseChangeEquiv S M d (s ⊗ₜ x) : _root_.SymmetricAlgebra S (S ⊗[R] M)) =
      scalarTensorBialgEquiv (k := R) (K := S) (s ⊗ₜ (x : _root_.SymmetricAlgebra R M)) := by
  rfl

end TauCeti.SymmetricAlgebra
