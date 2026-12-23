/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import TauCeti.Algebra.Homology.TotalComplex.AcyclicAssembly

/-!
# The lowest column of a double complex

Let `K` be a double complex in a preadditive category with finite coproducts, whose columns vanish
in positions `p < -b`. The column in position `-b` is a quotient of `K`, so the total complex of
`K` projects to the shift `(K.X (-b))⟦b⟧`. The kernel is the total complex of the columns in
positions `p > -b`, and the sequence is split in each degree. Its connecting map is given by the
horizontal differential of `K` from position `-b` to position `-b + 1`.

## Main definitions

* `HomologicalComplex₂.totalToColumn`: the projection of the total complex to the lowest column.
* `HomologicalComplex₂.upperColumns`: the double complex of the other columns.
* `HomologicalComplex₂.lowestColumnSplitting`: the splitting in each degree.

## Main results

* `HomologicalComplex₂.homOfDegreewiseSplit_lowestColumn`: the connecting map and the horizontal
  differential.

## Implementation notes

The short complex is the image of `HomologicalComplex₂.totalShortComplex` of the brutal truncation
`CochainComplex.stupidTruncShortComplex K (-b)` of `K` in its columns, and its splitting is the
image of `HomologicalComplex₂.totalShortComplexSplitting`. The total complex of the lowest column is
identified with the shifted column by `HomologicalComplex₂.shiftIsoTotalOfIsZero`.
-/

public section

open CategoryTheory Limits HomologicalComplex CochainComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
  (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (b : ℤ)

/-- The double complex of the columns of `K` in positions `p > -b`. -/
noncomputable abbrev upperColumns :
    HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  K.stupidTrunc (ComplexShape.embeddingUpIntGE (-b + 1))

/-- The inclusion of the columns in positions `p > -b`. -/
noncomputable abbrev upperColumnsι : K.upperColumns b ⟶ K :=
  K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (-b + 1))

/-- The double complex of the columns in positions `p > -b` vanishes in the other positions. -/
lemma isZero_upperColumns_X {p : ℤ} (hp : p ≤ -b) : IsZero ((K.upperColumns b).X p) :=
  CochainComplex.isZero_stupidTrunc_embeddingUpIntGE_X K (-b + 1) (by lia)

/-- The projection to the columns in positions `p > -b`. It need not commute with the horizontal
differentials. -/
noncomputable def upperColumnsRetraction (p : ℤ) : K.X p ⟶ (K.upperColumns b).X p :=
  (CochainComplex.stupidTruncShortComplexSplitting K (-b) p).r

/-- The projection to the upper columns is a retraction of the inclusion. -/
@[reassoc (attr := simp)]
lemma upperColumnsι_retraction (p : ℤ) :
    (K.upperColumnsι b).f p ≫ K.upperColumnsRetraction b p = 𝟙 _ :=
  (CochainComplex.stupidTruncShortComplexSplitting K (-b) p).f_r

/-- In positions `p > -b` the projection to the upper columns is inverse to the inclusion. -/
lemma upperColumnsRetraction_ι {p : ℤ} (hp : -b < p) :
    K.upperColumnsRetraction b p ≫ (K.upperColumnsι b).f p = 𝟙 _ := by
  let σ := CochainComplex.stupidTruncShortComplexSplitting K (-b) p
  have hs : σ.s = 0 :=
    (CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X K (-b) hp).eq_of_src _ _
  have h := σ.id
  rw [hs, comp_zero, add_zero] at h
  exact h

/-- In position `-b` the projection to the brutal truncation in positions `≤ -b` is inverse to the
section of the splitting. -/
private lemma πStupidTrunc_f_splitting_s :
    (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))).f (-b) ≫
      (CochainComplex.stupidTruncShortComplexSplitting K (-b) (-b)).s = 𝟙 _ := by
  let σ := CochainComplex.stupidTruncShortComplexSplitting K (-b) (-b)
  have hr : σ.r = 0 := (K.isZero_upperColumns_X b le_rfl).eq_of_tgt _ _
  have h := σ.id
  rw [hr, zero_comp, zero_add] at h
  exact h

section Total

variable [HasFiniteCoproducts C] [K.HasTotal (ComplexShape.up ℤ)]
  (hK : ∀ p, p < -b → IsZero (K.X p))

/-- The brutal truncation of `K` in positions `≤ -b`, which is concentrated in position `-b`. -/
private noncomputable abbrev lowestColumn :
    HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  K.stupidTrunc (ComplexShape.embeddingUpIntLE (-b))

omit [HasFiniteCoproducts C] [K.HasTotal (ComplexShape.up ℤ)] in
include hK in
private lemma isZero_lowestColumn_X {p : ℤ} (hp : p ≠ -b) : IsZero ((K.lowestColumn b).X p) :=
  CochainComplex.isZero_stupidTrunc_embeddingUpIntLE_X_of_isZero K (-b) (-b) hK (by lia)

omit [K.HasTotal (ComplexShape.up ℤ)] in
include hK in
private lemma hasTotal_lowestColumn : (K.lowestColumn b).HasTotal (ComplexShape.up ℤ) :=
  hasTotal_of_isZero_X _ (-b) (-b) fun _ hp ↦ K.isZero_lowestColumn_X b hK (by lia)

/-- The total complex of the brutal truncation of `K` in positions `≤ -b`, which is concentrated
in position `-b`, is the shift of the column `K.X (-b)` by `b`. -/
private noncomputable def lowestColumnTotalIso :
    haveI := K.hasTotal_lowestColumn b hK
    (K.lowestColumn b).total (ComplexShape.up ℤ) ≅ (K.X (-b))⟦b⟧ :=
  haveI := K.hasTotal_lowestColumn b hK
  haveI := K.isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE (-b)) (i := 0) (i' := -b)
    (by simp)
  (shiftIsoTotalOfIsZero _ (-b) fun _ hp ↦ K.isZero_lowestColumn_X b hK hp).symm ≪≫
    (CategoryTheory.shiftFunctor _ (-(-b))).mapIso
      (asIso ((K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))).f (-b))).symm ≪≫
    (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) b 0 (-(-b)) (by lia)).app _ ≪≫
    (CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).app _

omit [K.HasTotal (ComplexShape.up ℤ)] in
private lemma lowestColumnTotalIso_inv_f (n : ℤ) :
    haveI := K.hasTotal_lowestColumn b hK
    (K.lowestColumnTotalIso b hK).inv.f n =
      ((K.X (-b)).XIsoOfEq (by lia : n + b = n + -(-b))).hom ≫
        ((K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))).f (-b)).f (n + -(-b)) ≫
          (K.lowestColumn b).ιTotal (ComplexShape.up ℤ) (-b) (n + -(-b)) n (by simp) := by
  simp [lowestColumnTotalIso, shiftFunctorAdd'_inv_app_f', shiftFunctorZero_inv_app_f,
    XIsoOfEq_shift]

/-- The projection of the total complex of a double complex to its lowest column. If the columns of
`K` vanish in positions `p < -b`, this is a chain map to the shift by `b` of the column in position
`-b`. -/
noncomputable def totalToColumn : K.total (ComplexShape.up ℤ) ⟶ (K.X (-b))⟦b⟧ :=
  haveI := K.hasTotal_lowestColumn b hK
  total.map (K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))) (ComplexShape.up ℤ) ≫
    (K.lowestColumnTotalIso b hK).hom

/-- The projection to the lowest column is the identity on that column. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalToColumn_f (q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (-b, q) = n) :
    K.ιTotal (ComplexShape.up ℤ) (-b) q n h ≫ (K.totalToColumn b hK).f n =
      ((K.X (-b)).XIsoOfEq (by simp only [ComplexShape.π_def] at h; lia : q = n + b)).hom := by
  have := K.hasTotal_lowestColumn b hK
  obtain rfl : q = n + -(-b) := by simp only [ComplexShape.π_def] at h; lia
  rw [← cancel_mono ((K.lowestColumnTotalIso b hK).inv.f n), Category.assoc, ← comp_f]
  simp [totalToColumn, lowestColumnTotalIso_inv_f]

/-- The projection to the lowest column vanishes on the other columns. -/
@[reassoc]
lemma ιTotal_totalToColumn_f_of_ne {p q n : ℤ}
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n)
    (hp : p ≠ -b) :
    K.ιTotal (ComplexShape.up ℤ) p q n h ≫ (K.totalToColumn b hK).f n = 0 := by
  have := K.hasTotal_lowestColumn b hK
  have h₀ : ((K.πStupidTrunc (ComplexShape.embeddingUpIntLE (-b))).f p).f q = 0 :=
    ((eval C _ q).map_isZero (K.isZero_lowestColumn_X b hK hp)).eq_of_tgt _ _
  rw [totalToColumn, comp_f, ιTotal_map_assoc, h₀, zero_comp]

variable [(K.upperColumns b).HasTotal (ComplexShape.up ℤ)]

/-- The projection to the lowest column vanishes on the total complex of the other columns. -/
lemma total_map_upperColumnsι_totalToColumn :
    total.map (K.upperColumnsι b) (ComplexShape.up ℤ) ≫ K.totalToColumn b hK = 0 := by
  have := K.hasTotal_lowestColumn b hK
  rw [totalToColumn, ← Category.assoc, ← total.map_comp,
    CochainComplex.ιStupidTruncGE_comp_πStupidTruncLE]
  ext n p q h
  simp [ιTotal_map_assoc]

/-- The total complex of the upper columns, the total complex of `K` and the shifted lowest column
form a short complex. -/
noncomputable abbrev lowestColumnShortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk _ _ (K.total_map_upperColumnsι_totalToColumn b hK)

/-- The short complex of the lowest column is isomorphic to the short complex of total complexes
of the brutal truncations of `K`. -/
private noncomputable def lowestColumnShortComplexIso :
    haveI := K.hasTotal_lowestColumn b hK
    totalShortComplex (ComplexShape.up ℤ) (CochainComplex.stupidTruncShortComplex K (-b)) ≅
      K.lowestColumnShortComplex b hK :=
  haveI := K.hasTotal_lowestColumn b hK
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (K.lowestColumnTotalIso b hK) (by simp)
    (by simp [totalToColumn])

/-- The short complex of the lowest column is split in each degree by the inclusion of that
column. -/
noncomputable def lowestColumnSplitting (n : ℤ) :
    ((K.lowestColumnShortComplex b hK).map (eval C _ n)).Splitting :=
  haveI := K.hasTotal_lowestColumn b hK
  (totalShortComplexSplitting (ComplexShape.up ℤ) (CochainComplex.stupidTruncShortComplex K (-b))
    (fun p q ↦ (CochainComplex.stupidTruncShortComplexSplitting K (-b) p).map (eval C _ q))
      n).ofIso ((eval C _ n).mapShortComplex.mapIso (K.lowestColumnShortComplexIso b hK))

/-- The section of the splitting is the inclusion of the lowest column. -/
lemma lowestColumnSplitting_s (n : ℤ) :
    (K.lowestColumnSplitting b hK n).s = K.ιTotal (ComplexShape.up ℤ) (-b) (n + b) n (by simp) := by
  have := K.hasTotal_lowestColumn b hK
  have h := K.πStupidTrunc_f_splitting_s b
  rw [lowestColumnSplitting, ShortComplex.Splitting.ofIso_s]
  dsimp [lowestColumnShortComplexIso, ShortComplex.isoMk, ShortComplex.homMk]
  rw [Category.comp_id, lowestColumnTotalIso_inv_f, Category.assoc, Category.assoc,
    ιTotal_totalShortComplexSplitting_s _ (CochainComplex.stupidTruncShortComplex K (-b)),
    ShortComplex.Splitting.map_s]
  dsimp
  rw [← comp_f_assoc, h, id_f, Category.id_comp]
  simp only [HomologicalComplex.XIsoOfEq, eqToIso.hom]
  exact K.XXIsoOfEq_hom_ιTotal (ComplexShape.up ℤ) (rfl : -b = -b) (by lia : n + b = n + -(-b)) n _

/-- The retraction of the splitting is the sum of the projections to the upper columns. -/
lemma lowestColumnSplitting_r (n : ℤ) :
    (K.lowestColumnSplitting b hK n).r = K.totalDesc fun p q h ↦
      (K.upperColumnsRetraction b p).f q ≫
        (K.upperColumns b).ιTotal (ComplexShape.up ℤ) p q n h := by
  have := K.hasTotal_lowestColumn b hK
  refine total.hom_ext _ fun p q h ↦ ?_
  rw [lowestColumnSplitting, ShortComplex.Splitting.ofIso_r]
  dsimp [lowestColumnShortComplexIso, ShortComplex.isoMk, ShortComplex.homMk]
  rw [Category.id_comp, Category.comp_id, ι_totalDesc,
    ιTotal_totalShortComplexSplitting_r _ (CochainComplex.stupidTruncShortComplex K (-b)),
    ShortComplex.Splitting.map_r]
  rfl

/-- **The connecting map of the lowest column.** The connecting map from the lowest column, in
position `-b`, to the total complex of the other columns, followed by the projection to the lowest
of those, in position `-b + 1`, is the horizontal differential of `K`. -/
lemma homOfDegreewiseSplit_lowestColumn {b' : ℤ} (hb : b' + 1 = b)
    (hL : ∀ p, p < -b' → IsZero ((K.upperColumns b).X p)) :
    homOfDegreewiseSplit _ (K.lowestColumnSplitting b hK) ≫
        ((K.upperColumns b).totalToColumn b' hL ≫ ((K.upperColumnsι b).f (-b'))⟦b'⟧')⟦(1 : ℤ)⟧' =
      (K.d (-b) (-b'))⟦b⟧' ≫
        (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) b' 1 b hb).hom.app _ := by
  ext n
  have h₁ : (ComplexShape.up ℤ).Rel (-b) (-b') := by simp only [ComplexShape.up_Rel]; lia
  have h₂ : (ComplexShape.up ℤ).Rel (n + b) (n + b + 1) := rfl
  have h₀ : K.upperColumnsRetraction b (-b) = 0 :=
    (K.isZero_upperColumns_X b le_rfl).eq_of_tgt _ _
  have hι : (K.upperColumnsRetraction b (-b')).f (n + b) ≫
      (((K.upperColumns b).X (-b')).XIsoOfEq (by lia : n + b = n + 1 + b')).hom ≫
        ((K.upperColumnsι b).f (-b')).f (n + 1 + b') =
      ((K.X (-b')).XIsoOfEq (by lia)).hom := by
    rw [← HomologicalComplex.XIsoOfEq_hom_naturality, ← HomologicalComplex.comp_f_assoc,
      K.upperColumnsRetraction_ι b (by lia), HomologicalComplex.id_f, Category.id_comp]
  dsimp
  simp only [homOfDegreewiseSplit_f, cocycleOfDegreewiseSplit, HomComplex.Cocycle.mk_coe,
    HomComplex.Cochain.mk_v, lowestColumnSplitting_s, lowestColumnSplitting_r]
  rw [total_d, shiftFunctorAdd'_hom_app_f']
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ι_D₁_assoc, ι_D₂_assoc]
  rw [K.d₁_eq _ h₁ (n + b) (n + 1) (by simp only [ComplexShape.π_def]; lia),
    K.d₂_eq _ _ h₂ (n + 1) (by simp only [ComplexShape.π_def]; lia)]
  simp [h₀, hι]

end Total

end HomologicalComplex₂
