/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import TauCeti.Algebra.Homology.TriangularDecomposition
import TauCeti.Algebra.Homology.DerivedCategory.KProjective

/-!
# Towers of K-projective complexes in the derived category

Let `0 = Y 0 ⟶ Y 1 ⟶ ⋯ ⟶ Y r` be a tower in the derived category of an abelian category, with
distinguished triangles `Y p ⟶ Y (p + 1) ⟶ G p ⟶ (Y p)⟦1⟧` whose third terms are represented by
K-projective complexes `G p`, for instance by bounded above complexes of projective objects. Then
`Y r` is represented by a complex `F` with terms `⨁ p, (G p).X n`. The differential of `F` is block
triangular: its diagonal blocks are the differentials of the `G p`, and it has no block from `G p`
to `G q` for `p < q`. A finite filtration of a complex by subcomplexes gives such a tower.

The block from `G (p + 1)` to `G p` is a chain map `G (p + 1) ⟶ (G p)⟦1⟧` and represents the
composite `G (p + 1) ⟶ (Y (p + 1))⟦1⟧ ⟶ (G p)⟦1⟧` of the maps in the triangles. The other blocks
aren't determined by the tower.

## Main results

* `DerivedCategory.exists_triangularDecomposition_of_tower`: the complex `F` and its triangular
  decomposition.
* `DerivedCategory.exists_triangularDecomposition_of_tower_succ`: the same for a nonempty tower,
  with the description of the blocks between consecutive pieces.
* `DerivedCategory.exists_triangularDecomposition_of_filtration`: the case of a finite filtration of
  a complex whose graded pieces are resolved by the `G p`.

## References

* I. M. Gelfand, M. M. Kapranov and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, Chapter 2, Lemmas 5.6 and 5.7 and the proof of
  Theorem 5.5, for the strands of a Koszul complex.
-/

public section

open CategoryTheory Limits Pretriangulated HomologicalComplex CochainComplex

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- One step of the construction. If `F` represents `Y` and `Y ⟶ Y' ⟶ G ⟶ Y⟦1⟧` is distinguished
with `G` K-projective, then an extension of `G` by `F` represents `Y'`, compatibly with the maps to
`G`. -/
theorem exists_iso_Q_obj_mappingCocone {F G : CochainComplex C ℤ} [G.IsKProjective]
    {Y Y' : DerivedCategory C} (a : Q.obj F ≅ Y) {f : Y ⟶ Y'} {g : Y' ⟶ Q.obj G}
    {h : Q.obj G ⟶ Y⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) :
    ∃ (z : G ⟶ F⟦(1 : ℤ)⟧) (e : Q.obj (mappingCocone z) ≅ Y'),
      Q.map z ≫ (Q.commShiftIso (1 : ℤ)).hom.app F ≫ a.hom⟦(1 : ℤ)⟧' = h ∧
        e.hom ≫ g = Q.map (mappingCocone.fst z) := by
  -- Lift the connecting morphism to a chain map to form the extension.
  obtain ⟨z, hz⟩ := CochainComplex.IsKProjective.Q_map_surjective G (F⟦(1 : ℤ)⟧)
    (h ≫ a.inv⟦(1 : ℤ)⟧' ≫ (Q.commShiftIso (1 : ℤ)).inv.app F)
  let c : Q.obj (F⟦(1 : ℤ)⟧) ≅ Y⟦(1 : ℤ)⟧ :=
    (Q.commShiftIso (1 : ℤ)).app F ≪≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso a
  have hc : Q.map z ≫ c.hom = h := by simp [c, hz, ← Functor.map_comp]
  obtain ⟨e, he₁, he₂⟩ := complete_distinguished_triangle_morphism₁ _ _
    (mappingCocone_triangle_distinguished z) (rot_of_distTriang _ hT) (𝟙 (Q.obj G)) c.hom
    (hc.trans (Category.id_comp h).symm)
  have : IsIso e := isIso₁_of_isIso₂₃
    (Triangle.homMk _ _ e (𝟙 (Q.obj G)) c.hom he₁ (hc.trans (Category.id_comp h).symm) he₂)
    (mappingCocone_triangle_distinguished z) (rot_of_distTriang _ hT)
    (inferInstanceAs (IsIso (𝟙 (Q.obj G)))) (inferInstanceAs (IsIso c.hom))
  exact ⟨z, asIso e, by simpa [c] using hc, he₁.symm.trans (Category.comp_id _)⟩

/-- **Assembly of a nonempty tower.** The block of the differential between consecutive pieces
represents the composite of the maps in the triangles. -/
theorem exists_triangularDecomposition_of_tower_succ {r : ℕ} (Y : Fin (r + 2) → DerivedCategory C)
    (hY : IsZero (Y 0)) (G : Fin (r + 1) → CochainComplex C ℤ) [∀ p, (G p).IsKProjective]
    (f : ∀ p, Y p.castSucc ⟶ Y p.succ) (g : ∀ p, Y p.succ ⟶ Q.obj (G p))
    (h : ∀ p, Q.obj (G p) ⟶ (Y p.castSucc)⟦(1 : ℤ)⟧)
    (hT : ∀ p, Triangle.mk (f p) (g p) (h p) ∈ distTriang _) :
    ∃ (F : CochainComplex C ℤ) (D : TriangularDecomposition F G)
      (e : Q.obj F ≅ Y (Fin.last (r + 1))) (w : F ⟶ G (Fin.last r)),
      (∀ n, w.f n = D.proj (Fin.last r) n) ∧ e.hom ≫ g (Fin.last r) = Q.map w ∧
      ∀ p : Fin r, ∃ δ : G p.succ ⟶ (G p.castSucc)⟦(1 : ℤ)⟧,
        (∀ n, D.inc p.succ n ≫ F.d n (n + 1) ≫ D.proj p.castSucc (n + 1) =
          δ.f n ≫ ((G p.castSucc).shiftFunctorObjXIso 1 n (n + 1) rfl).hom) ∧
        Q.map δ ≫ (Q.commShiftIso (1 : ℤ)).hom.app (G p.castSucc) =
          h p.succ ≫ (g p.castSucc)⟦(1 : ℤ)⟧' := by
  induction r with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have : IsIso (g 0) := (Triangle.isZero₁_iff_isIso₂ _ (hT 0)).1 hY
    exact ⟨G 0, .single G 0, (asIso (g 0)).symm, 𝟙 _,
      fun n ↦ (TriangularDecomposition.single_proj_self G 0 n).symm, by simp, fun p ↦ p.elim0⟩
  | succ r ih =>
    obtain ⟨F, D, a, w, hw, haw, hD⟩ := ih (fun p ↦ Y p.castSucc) hY (fun p ↦ G p.castSucc)
      (fun p ↦ f p.castSucc) (fun p ↦ g p.castSucc) (fun p ↦ h p.castSucc) fun p ↦ hT p.castSucc
    obtain ⟨z, e, hz, he⟩ := exists_iso_Q_obj_mappingCocone a (hT (Fin.last (r + 1)))
    refine ⟨mappingCocone z, triangularDecompositionMappingCocone z D, e, mappingCocone.fst z,
      fun n ↦ ?_, he, fun p ↦ ?_⟩
    · exact (triangularDecompositionMappingCocone_proj_last z D n).symm
    · cases p using Fin.lastCases with
      | last =>
        refine ⟨z ≫ w⟦(1 : ℤ)⟧', fun n ↦ ?_, ?_⟩
        · refine (triangularDecompositionMappingCocone_inc_last_d_proj_castSucc z D _ n).trans ?_
          rw [← hw]
          simp [shiftFunctorObjXIso]
        · rw [Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality, ← haw,
            Functor.map_comp, reassoc_of% hz]
          rfl
      | cast p =>
        obtain ⟨δ, hδ, hδ'⟩ := hD p
        exact ⟨δ, fun n ↦ (triangularDecompositionMappingCocone_inc_castSucc_d_proj_castSucc
          z D p.succ p.castSucc n (n + 1)).trans (hδ n), hδ'⟩

/-- **Assembly of a tower.** Let `Y 0 ⟶ ⋯ ⟶ Y r` be a tower in the derived category with `Y 0` zero
and distinguished triangles `Y p ⟶ Y (p + 1) ⟶ G p ⟶ (Y p)⟦1⟧`, where the complexes `G p` are
K-projective. Then `Y r` is represented by a complex with terms `⨁ p, (G p).X n` and block
triangular differential, with the differentials of the `G p` on the diagonal. -/
theorem exists_triangularDecomposition_of_tower {r : ℕ} (Y : Fin (r + 1) → DerivedCategory C)
    (hY : IsZero (Y 0)) (G : Fin r → CochainComplex C ℤ) [∀ p, (G p).IsKProjective]
    (f : ∀ p, Y p.castSucc ⟶ Y p.succ) (g : ∀ p, Y p.succ ⟶ Q.obj (G p))
    (h : ∀ p, Q.obj (G p) ⟶ (Y p.castSucc)⟦(1 : ℤ)⟧)
    (hT : ∀ p, Triangle.mk (f p) (g p) (h p) ∈ distTriang _) :
    ∃ F : CochainComplex C ℤ,
      Nonempty (TriangularDecomposition F G) ∧ Nonempty (Q.obj F ≅ Y (Fin.last r)) := by
  cases r with
  | zero =>
    obtain ⟨F, hF⟩ := HasZeroObject.zero (C := CochainComplex C ℤ)
    exact ⟨F, ⟨.ofIsEmpty hF G⟩, ⟨(Q.map_isZero hF).iso hY⟩⟩
  | succ r =>
    obtain ⟨F, D, e, -⟩ := exists_triangularDecomposition_of_tower_succ Y hY G f g h hT
    exact ⟨F, ⟨D⟩, ⟨e⟩⟩

/-- **Assembly of a finite filtration.** Let `0 = Φ 0 ⟶ ⋯ ⟶ Φ r` be cochain complexes with short
exact sequences `0 ⟶ Φ p ⟶ Φ (p + 1) ⟶ S p ⟶ 0`, and let `s p : G p ⟶ S p` be quasi-isomorphisms
from K-projective complexes. Then `Φ r` is isomorphic in the derived category to a complex with
terms `⨁ p, (G p).X n` and block triangular differential, with the differentials of the `G p` on the
diagonal. The block from `G (p + 1)` to `G p` represents the connecting map from `S (p + 1)` to
`(S p)⟦1⟧` under the given quasi-isomorphisms. -/
theorem exists_triangularDecomposition_of_filtration {r : ℕ} (Φ : Fin (r + 1) → CochainComplex C ℤ)
    (hΦ : IsZero (Φ 0)) {S : Fin r → CochainComplex C ℤ} {i : ∀ p, Φ p.castSucc ⟶ Φ p.succ}
    {π : ∀ p, Φ p.succ ⟶ S p} {w : ∀ p, i p ≫ π p = 0}
    (hS : ∀ p, (ShortComplex.mk (i p) (π p) (w p)).ShortExact)
    (G : Fin r → CochainComplex C ℤ) [∀ p, (G p).IsKProjective] (s : ∀ p, G p ⟶ S p)
    [∀ p, QuasiIso (s p)] :
    ∃ (F : CochainComplex C ℤ) (D : TriangularDecomposition F G),
      Nonempty (Q.obj F ≅ Q.obj (Φ (Fin.last r))) ∧
      ∀ (p : Fin r) (hp : p.val + 1 < r), let q : Fin r := ⟨p.val + 1, hp⟩
        ∃ δ : G q ⟶ (G p)⟦(1 : ℤ)⟧,
          (∀ n, D.inc q n ≫ F.d n (n + 1) ≫ D.proj p (n + 1) =
            δ.f n ≫ ((G p).shiftFunctorObjXIso 1 n (n + 1) rfl).hom) ∧
          Q.map δ ≫ (Q.commShiftIso (1 : ℤ)).hom.app (G p) ≫ (Q.map (s p))⟦(1 : ℤ)⟧' =
            Q.map (s q) ≫ (triangleOfSES (hS q)).mor₃ ≫ (Q.map (π p))⟦(1 : ℤ)⟧' := by
  cases r with
  | zero =>
    obtain ⟨F, hF⟩ := HasZeroObject.zero (C := CochainComplex C ℤ)
    exact ⟨F, .ofIsEmpty hF G, ⟨(Q.map_isZero hF).iso (Q.map_isZero hΦ)⟩, fun p ↦ p.elim0⟩
  | succ r =>
    let e (p : Fin (r + 1)) : Q.obj (G p) ≅ Q.obj (S p) := asIso (Q.map (s p))
    have hT (p : Fin (r + 1)) : Triangle.mk (Q.map (i p)) (Q.map (π p) ≫ (e p).inv)
        ((e p).hom ≫ (triangleOfSES (hS p)).mor₃) ∈ distTriang _ := by
      refine isomorphic_distinguished _ (triangleOfSES_distinguished (hS p)) _ ?_
      exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (e p) (by simp) (by simp) (by simp)
    obtain ⟨F, D, a, -, -, -, hD⟩ := exists_triangularDecomposition_of_tower_succ
      (fun p ↦ Q.obj (Φ p)) (Q.map_isZero hΦ) G _ _ _ hT
    refine ⟨F, D, ⟨a⟩, fun p hp ↦ ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin r, j.castSucc = p := ⟨⟨p, by lia⟩, rfl⟩
    obtain ⟨δ, hδ, hδ'⟩ := hD j
    refine ⟨δ, hδ, ?_⟩
    simpa [e, Fin.succ, ← Functor.map_comp] using congr($hδ' ≫ (Q.map (s j.castSucc))⟦(1 : ℤ)⟧')

end DerivedCategory
