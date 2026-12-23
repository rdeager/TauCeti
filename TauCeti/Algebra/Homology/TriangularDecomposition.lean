/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Order.Fin.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic

/-!
# Complexes with a block triangular differential

Let `G p` be a family of homological complexes in a preadditive category, indexed by a finite
type with a relation `<`. A triangular decomposition of a complex `F` with pieces `G p` identifies
each term `Fₙ` with the direct sum of the `(G p)ₙ`, such that the block of the differential from
`G p` to itself is the differential of `G p` and the block from `G p` to `G q` is zero for `p < q`.
When the index type is linearly ordered, the differential of `F` lowers the index or preserves it.
This describes a finite filtration of `F` by subcomplexes that splits in each degree, with graded
pieces `G p`.

The direct sum is given by inclusions and projections, so that decompositions can be extended one
piece at a time without reindexing biproducts. The isomorphism with the biproduct is
`HomologicalComplex.TriangularDecomposition.XIso`.

For cochain complexes, a map `z : G ⟶ F⟦1⟧` gives the extension `CochainComplex.mappingCocone z` of
`G` by `F`. If `F` has a triangular decomposition, so does the extension, with the new piece `G` on
top. The new blocks of the differential are the components of `z`.

## Main definitions

* `HomologicalComplex.TriangularDecomposition`: triangular decompositions of a complex.
* `HomologicalComplex.TriangularDecomposition.XIso`: the terms are biproducts of the terms of the
  pieces.
* `HomologicalComplex.TriangularDecomposition.single`: a complex as its own only piece.
* `CochainComplex.triangularDecompositionMappingCocone`: the decomposition of an extension.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] {ι J : Type*} {c : ComplexShape ι}

/-- A decomposition of the terms of a complex `F` as direct sums of the terms of the complexes
`G p`, for which the differential of `F` is block triangular with the differentials of the `G p` on
the diagonal. -/
structure TriangularDecomposition [Fintype J] [LT J] (F : HomologicalComplex C c)
    (G : J → HomologicalComplex C c) where
  /-- The inclusion of a piece in each degree. It need not be a chain map. -/
  inc (p : J) (n : ι) : (G p).X n ⟶ F.X n
  /-- The projection to a piece in each degree. It need not be a chain map. -/
  proj (p : J) (n : ι) : F.X n ⟶ (G p).X n
  inc_proj_self (p : J) (n : ι) : inc p n ≫ proj p n = 𝟙 _
  inc_proj_of_ne {p q : J} (h : p ≠ q) (n : ι) : inc p n ≫ proj q n = 0
  sum_proj_inc (n : ι) : ∑ p, proj p n ≫ inc p n = 𝟙 (F.X n)
  inc_d_proj_self (p : J) (i j : ι) : inc p i ≫ F.d i j ≫ proj p j = (G p).d i j
  inc_d_proj_of_lt {p q : J} (h : p < q) (i j : ι) : inc p i ≫ F.d i j ≫ proj q j = 0

namespace TriangularDecomposition

attribute [reassoc (attr := simp)] inc_proj_self inc_d_proj_self
attribute [reassoc] inc_proj_of_ne inc_d_proj_of_lt

section

variable [Fintype J] [LT J] {F : HomologicalComplex C c} {G : J → HomologicalComplex C c}
  (D : TriangularDecomposition F G)

/-- The terms of a complex with a triangular decomposition are the biproducts of the terms of the
pieces. -/
def XIso (n : ι) [HasBiproduct fun p ↦ (G p).X n] : F.X n ≅ ⨁ fun p ↦ (G p).X n where
  hom := biproduct.lift fun p ↦ D.proj p n
  inv := biproduct.desc fun p ↦ D.inc p n
  hom_inv_id := by rw [biproduct.lift_desc, D.sum_proj_inc]
  inv_hom_id := by
    classical
    refine biproduct.hom_ext' _ _ fun p ↦ biproduct.hom_ext _ _ fun q ↦ ?_
    by_cases h : p = q
    · subst h
      simp
    · simp [biproduct.ι_π_ne _ h, D.inc_proj_of_ne h]

/-- The biproduct inclusions correspond to the inclusions of the decomposition. -/
@[reassoc (attr := simp)]
lemma ι_XIso_inv (n : ι) [HasBiproduct fun p ↦ (G p).X n] (p : J) :
    biproduct.ι (fun p ↦ (G p).X n) p ≫ (D.XIso n).inv = D.inc p n := by
  simp [XIso]

/-- The biproduct projections correspond to the projections of the decomposition. -/
@[reassoc (attr := simp)]
lemma XIso_hom_π (n : ι) [HasBiproduct fun p ↦ (G p).X n] (p : J) :
    (D.XIso n).hom ≫ biproduct.π (fun p ↦ (G p).X n) p = D.proj p n := by
  simp [XIso]

end

/-- A complex has a triangular decomposition with itself as the only piece. -/
def single [Fintype J] [Subsingleton J] [Preorder J] (G : J → HomologicalComplex C c) (j : J) :
    TriangularDecomposition (G j) G where
  inc p n := (eqToHom (congrArg G (Subsingleton.elim p j))).f n
  proj p n := (eqToHom (congrArg G (Subsingleton.elim j p))).f n
  inc_proj_self p n := by simp
  inc_proj_of_ne h := (h (Subsingleton.elim _ _)).elim
  sum_proj_inc n := by simp [Fintype.sum_subsingleton _ j]
  inc_d_proj_self p i j' := by
    obtain rfl := Subsingleton.elim p j
    simp
  inc_d_proj_of_lt h := (h.ne (Subsingleton.elim _ _)).elim

/-- The inclusion of the only piece in a complex is the identity. -/
@[simp]
lemma single_inc_self [Fintype J] [Subsingleton J] [Preorder J] (G : J → HomologicalComplex C c)
    (j : J) (n : ι) : (single G j).inc j n = 𝟙 _ :=
  (rfl)

/-- The projection of a complex to its only piece is the identity. -/
@[simp]
lemma single_proj_self [Fintype J] [Subsingleton J] [Preorder J] (G : J → HomologicalComplex C c)
    (j : J) (n : ι) : (single G j).proj j n = 𝟙 _ :=
  (rfl)

/-- The zero complex has a triangular decomposition without pieces. -/
def ofIsEmpty [Fintype J] [IsEmpty J] [LT J] {F : HomologicalComplex C c} (hF : IsZero F)
    (G : J → HomologicalComplex C c) : TriangularDecomposition F G where
  inc p := isEmptyElim p
  proj p := isEmptyElim p
  inc_proj_self p := isEmptyElim p
  inc_proj_of_ne {p} := isEmptyElim p
  sum_proj_inc n := ((eval C c n).map_isZero hF).eq_of_src _ _
  inc_d_proj_self p := isEmptyElim p
  inc_d_proj_of_lt {p} := isEmptyElim p

end TriangularDecomposition

end HomologicalComplex

namespace CochainComplex

open HomologicalComplex HomComplex

variable {C : Type*} [Category* C] [Preadditive C]

variable {F : CochainComplex C ℤ} {r : ℕ} {G : Fin (r + 1) → CochainComplex C ℤ}
  (z : G (Fin.last r) ⟶ F⟦(1 : ℤ)⟧) [HasHomotopyCofiber z]

/-- If `F` has a triangular decomposition with pieces `G 0, …, G (r - 1)`, the extension of `G r` by
`F` given by a map `z : G r ⟶ F⟦1⟧` has a triangular decomposition with pieces `G 0, …, G r`. -/
def triangularDecompositionMappingCocone
    (D : TriangularDecomposition F fun p : Fin r ↦ G p.castSucc) :
    TriangularDecomposition (mappingCocone z) G where
  inc p n := Fin.lastCases ((mappingCocone.inl z).v n n (add_zero n))
    (fun p ↦ D.inc p n ≫ mappingCocone.incShift z n) p
  proj p n := Fin.lastCases ((mappingCocone.fst z).f n)
    (fun p ↦ mappingCocone.projShift z n ≫ D.proj p n) p
  inc_proj_self p n := by cases p using Fin.lastCases <;> simp
  inc_proj_of_ne {p q} h n := by
    cases p using Fin.lastCases <;> cases q using Fin.lastCases
    · exact (h rfl).elim
    · simp
    · simp
    · simp [D.inc_proj_of_ne (fun h' ↦ h (congrArg _ h'))]
  sum_proj_inc n := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Category.assoc]
    have h := congr(mappingCocone.projShift z n ≫ $(D.sum_proj_inc n) ≫ mappingCocone.incShift z n)
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp] at h
    rw [h, mappingCocone.projShift_incShift_add]
  inc_d_proj_self p i j := by
    cases p using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      rw [← (mappingCocone.fst z).comm, mappingCocone.inl_v_fst_f_assoc]
    | cast p => simp
  inc_d_proj_of_lt {p q} h i j := by
    cases p using Fin.lastCases with
    | last => exact (h.not_ge (Fin.le_last q)).elim
    | cast p =>
      cases q using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Category.assoc]
        rw [← (mappingCocone.fst z).comm, mappingCocone.incShift_fst_f_assoc, zero_comp, comp_zero]
      | cast q => simp [D.inc_d_proj_of_lt (Fin.castSucc_lt_castSucc_iff.1 h)]

section

variable (D : TriangularDecomposition F fun p : Fin r ↦ G p.castSucc)

/-- The new piece is included by the inclusion of `G r` in the extension. -/
@[simp]
lemma triangularDecompositionMappingCocone_inc_last (n : ℤ) :
    (triangularDecompositionMappingCocone z D).inc (Fin.last r) n =
      (mappingCocone.inl z).v n n (add_zero n) :=
  Fin.lastCases_last ..

/-- The old pieces are included through `F`. -/
@[simp]
lemma triangularDecompositionMappingCocone_inc_castSucc (p : Fin r) (n : ℤ) :
    (triangularDecompositionMappingCocone z D).inc p.castSucc n =
      D.inc p n ≫ mappingCocone.incShift z n :=
  Fin.lastCases_castSucc ..

/-- The projection to the new piece is the chain map from the extension to `G r`. -/
@[simp]
lemma triangularDecompositionMappingCocone_proj_last (n : ℤ) :
    (triangularDecompositionMappingCocone z D).proj (Fin.last r) n = (mappingCocone.fst z).f n :=
  Fin.lastCases_last ..

/-- The projections to the old pieces factor through `F`. -/
@[simp]
lemma triangularDecompositionMappingCocone_proj_castSucc (p : Fin r) (n : ℤ) :
    (triangularDecompositionMappingCocone z D).proj p.castSucc n =
      mappingCocone.projShift z n ≫ D.proj p n :=
  Fin.lastCases_castSucc ..

/-- The blocks of the differential from the new piece to an old one are the components of `z`. -/
lemma triangularDecompositionMappingCocone_inc_last_d_proj_castSucc (p : Fin r) (n : ℤ) :
    (triangularDecompositionMappingCocone z D).inc (Fin.last r) n ≫
        (mappingCocone z).d n (n + 1) ≫
          (triangularDecompositionMappingCocone z D).proj p.castSucc (n + 1) =
      z.f n ≫ (F.shiftFunctorObjXIso 1 n (n + 1) rfl).hom ≫ D.proj p (n + 1) := by
  simp

/-- The blocks of the differential between old pieces are those of `F`. -/
lemma triangularDecompositionMappingCocone_inc_castSucc_d_proj_castSucc (p q : Fin r) (i j : ℤ) :
    (triangularDecompositionMappingCocone z D).inc p.castSucc i ≫ (mappingCocone z).d i j ≫
        (triangularDecompositionMappingCocone z D).proj q.castSucc j =
      D.inc p i ≫ F.d i j ≫ D.proj q j := by
  simp

end

end CochainComplex
