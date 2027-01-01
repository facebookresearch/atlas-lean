/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.CertificatePaths
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring
import MathlibExt.Dynamics.FiniteTransformationPowers

/-!
# Certificates that fit a representative

A certificate fits a representative of `φ` when its lists of symbols are paths of the tree between
the right vertices, and the lists for the images of edges are not empty. Suppose also that the words
in `A` represent the images of the generators under `φ`, and that the lists for the images of edges
do not backtrack. Then the symbols determine when two vertices are equal, the first edge of the
image of an oriented edge, and which turns are legal.
-/

namespace MetaMathlibExt.FreeSplitting.Internal.Cert

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

open FreeGroup

variable {n : ℕ} {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {C : Code n}

/-- The paths of the certificate are paths in the tree of the representative between the right
vertices, and those on the images of edges are not empty. -/
public structure Fits (hm : 0 < cm C) (r : Rep φ (Fin (cm C))) : Prop where
  P : ∀ i : Fin n, IsP hm r (vt hm r s₀) (cP C i) (of i • vt hm r s₀)
  Q : ∀ j < cm C, IsP hm r (vt hm r s₀) (cQ C j) (vt hm r ([], j, false))
  I : ∀ j < cm C, cI C j ≠ [] ∧
    IsP hm r (r.f (vt hm r ([], j, false))) (cI C j) (r.f (vt hm r ([], j, true)))

variable {hm : 0 < cm C} {r : Rep φ (Fin (cm C))}

-- Reducing an index modulo the number of orbits does not change the orbit of edges.
public theorem idx_mod (j : ℕ) : idx hm (j % cm C) = idx hm j := Fin.ext (Nat.mod_mod _ _)

-- The vertex of a symbol is a translate of the vertex with the empty word.
public theorem vt_smul (w : Word n) (t : ℕ × Bool) :
    vt hm r (w, t) = FreeGroup.mk w • vt hm r ([], t) := by
  have := vt_shift (hm := hm) (r := r) w [] t
  rwa [List.append_nil] at this

private theorem vt_mod (w : Word n) (j : ℕ) (b : Bool) :
    vt hm r (w, j % cm C, b) = vt hm r (w, j, b) := by
  simp only [vt, idx_mod]

-- Keys and edges determine each other.
public theorem key_eq_iff (hm : 0 < cm C) {s s' : Sy n} :
    key C s = key C s' ↔ ed hm s = ed hm s' := by
  simp only [key, ed, idx, Prod.mk.injEq, Fin.mk.injEq]
  refine and_congr_left fun _ => ⟨fun h => reduce.exact h, fun h => ?_⟩
  simpa only [toWord_mk] using congrArg FreeGroup.toWord h

-- The number of occurrences of a key is the number of symbols with this edge.
public theorem occ_eq (hm : 0 < cm C) (L : List (Sy n)) (s : Sy n) :
    occ C L (key C s) = cnt hm L (ed hm s) := by
  unfold occ cnt
  rw [List.count, List.countP_map]
  refine List.countP_congr fun s' _ => ?_
  simp [key_eq_iff hm]

-- The parity test passes if and only if every edge occurs an even number of times.
public theorem evB_iff (hm : 0 < cm C) (L : List (Sy n)) :
    evB C L = true ↔ ∀ e, cnt hm L e % 2 = 0 := by
  unfold evB
  rw [List.all_eq_true]
  constructor
  · intro h e
    by_cases h1 : ∃ s ∈ L, ed hm s = e
    · obtain ⟨s, hs, rfl⟩ := h1
      have := h s hs
      rw [decide_eq_true_eq, occ_eq hm] at this
      exact this
    · have h2 : cnt hm L e = 0 := by
        unfold cnt
        rw [List.countP_eq_zero]
        intro s hs
        simpa using fun h => h1 ⟨s, hs, h⟩
      rw [h2]
  · intro h s _
    rw [decide_eq_true_eq, occ_eq hm]; exact h _

-- Occurrences in two lists add up when the lists are joined.
public theorem cnt_append (L L' : List (Sy n)) (e : FreeGroup (Fin n) × Fin (cm C)) :
    cnt hm (L ++ L') e = cnt hm L e + cnt hm L' e := List.countP_append

-- If the words in `A` represent the images of the generators under `φ`, then substituting them for
-- the generators computes the image under `φ`.
public theorem mk_sbst {A : List (Word n)} (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i []))
    (w : Word n) : FreeGroup.mk (sbst A w) = φ (FreeGroup.mk w) := by
  have h : (FreeGroup.lift (Sum.elim of fun i => FreeGroup.mk (A.getD i []))).comp
      (FreeGroup.map fun i : Fin n => (Sum.inr (i : ℕ) : Fin n ⊕ ℕ)) = φ.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun i => by simp [hA]
  rw [sbst, ← Equation.lift_eq_mk_subst]
  exact DFunLike.congr_fun h (FreeGroup.mk w)

namespace Fits

-- In this namespace the certificate fits the representative.
variable (H : Fits hm r)
include H

-- The list `coc C w` is a path from the base vertex to its translate by `w`.
public theorem coc (w : Word n) :
    IsP hm r (vt hm r s₀) (coc C w) (FreeGroup.mk w • vt hm r s₀) := by
  induction w with
  | nil => rw [← one_eq_mk, one_smul]; rfl
  | cons x w ih =>
    have h1 : (FreeGroup.mk (x :: w) : FreeGroup (Fin n)) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [mul_mk]; rfl
    have h2 : Cert.coc C (x :: w) = cocStep C x (Cert.coc C w) := rfl
    rw [h1, h2, mul_smul]
    obtain ⟨i, b⟩ := x
    have h3 := ih.shift [(i, b)]
    cases b
    · have h4 : (FreeGroup.mk [(i, false)] : FreeGroup (Fin n)) = (of i)⁻¹ := by
        simp [of, inv_mk, invRev]
      have h5 := ((H.P i).rv.append ih).shift [(i, false)]
      rw [h4, inv_smul_smul] at h5
      rw [h4]
      exact h5
    · exact (H.P i).append h3

-- The position of a symbol is a path to its vertex.
public theorem pos (s : Sy n) : IsP hm r (vt hm r s₀) (pos C s) (vt hm r s) := by
  obtain ⟨w, j, b⟩ := s
  have h1 := H.Q (j % cm C) (Nat.mod_lt _ hm)
  rw [vt_mod] at h1
  have h2 := (H.coc w).append (h1.shift w)
  rw [← vt_smul] at h2
  unfold Cert.pos
  cases b
  · simpa using h2
  · exact h2.append (IsP.single (w, j, false))

-- Two symbols are equivalent if and only if they stand for the same vertex.
public theorem eqvB_iff (x y : Sy n) : eqvB C x y = true ↔ vt hm r x = vt hm r y := by
  have h1 := (H.pos x).rv.append (H.pos y)
  have h2 : ∀ (L : List (Sy n)) e, cnt hm (rv L) e = cnt hm L e := by
    intro L e
    unfold cnt rv
    rw [List.countP_reverse, List.countP_map]
    rfl
  unfold eqvB
  rw [evB_iff hm]
  constructor
  · intro h
    refine r.T.eq_of_sep_eq_empty (Set.eq_empty_iff_forall_notMem.2 fun e he => ?_)
    have h3 := (h1.odd_iff e).1 he
    have h4 := h e
    rw [cnt_append] at h3 h4
    rw [h2] at h3
    omega
  · intro h e
    by_contra h3
    have h4 := (h1.odd_iff e).2 (by
      rw [cnt_append] at h3 ⊢
      rw [h2]; omega)
    rw [h] at h4
    exact h4 rfl

-- From here on the words in `A` represent the images of the generators under `φ`.
variable {A : List (Word n)} (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i []))
include hA

-- The image of the oriented edge `s` is a path that starts with the symbol `fs A C s`.
public theorem img (s : Sy n) : ∃ L, IsP hm r (r.f (vt hm r s)) (fs A C s :: L)
    (r.f (vt hm r (flp s))) ∧
    fs A C s :: L = shift (sbst A s.1) (if s.2.2 then rv (cI C (s.2.1 % cm C)) else
      cI C (s.2.1 % cm C)) := by
  obtain ⟨w, j, b⟩ := s
  obtain ⟨h1, h2⟩ := H.I (j % cm C) (Nat.mod_lt _ hm)
  rw [vt_mod, vt_mod] at h2
  have key : ∀ (b : Bool) (L : List (Sy n)), L ≠ [] →
      IsP hm r (r.f (vt hm r ([], j, b))) L (r.f (vt hm r ([], j, !b))) →
      ∃ L', IsP hm r (r.f (vt hm r (w, j, b))) ((sbst A w ++ (L.getD 0 s₀).1, (L.getD 0 s₀).2) ::
          L')
        (r.f (vt hm r (w, j, !b))) ∧
        (sbst A w ++ (L.getD 0 s₀).1, (L.getD 0 s₀).2) :: L' = shift (sbst A w) L := by
    intro b L hL hp
    cases L with
    | nil => exact (hL rfl).elim
    | cons s L =>
      refine ⟨shift (sbst A w) L, ?_, rfl⟩
      have h3 := hp.shift (sbst A w)
      rw [mk_sbst hA, ← r.f_smul, ← r.f_smul, ← vt_smul, ← vt_smul] at h3
      exact h3
  cases b
  · exact key false _ h1 h2
  · refine key true (rv (cI C (j % cm C))) ?_ h2.rv
    intro h3
    refine h1 ?_
    simpa [rv] using h3

-- The image of a symbol stands for the image of its vertex.
public theorem vt_fs (s : Sy n) : vt hm r (fs A C s) = r.f (vt hm r s) := by
  obtain ⟨L, hL, -⟩ := H.img hA s
  exact hL.1.symm

/-- The paths listed for the images of the edges do not backtrack. -/
@[expose] public def Reduced (hm : 0 < cm C) : Prop :=
  ∀ j < cm C, (cI C j).IsChain fun s s' => ed hm s ≠ ed hm s'

omit H hA in
-- Translation of a list preserves the absence of backtracking.
public theorem chain_shift {L : List (Sy n)} (hL : L.IsChain fun s s' => ed hm s ≠ ed hm s')
    (u : Word n) :
    (shift u L).IsChain fun s s' => ed hm s ≠ ed hm s' := by
  unfold shift
  rw [List.isChain_map]
  refine hL.imp fun s s' h h' => h ?_
  simp only [ed, Prod.mk.injEq, ← mul_mk, mul_right_inj] at h' ⊢
  exact h'

omit H hA in
private theorem chain_rv {L : List (Sy n)} (hL : L.IsChain fun s s' => ed hm s ≠ ed hm s') :
    (rv L).IsChain fun s s' => ed hm s ≠ ed hm s' := by
  unfold rv
  rw [List.isChain_reverse, List.isChain_map]
  exact hL.imp fun s s' h h' => h h'.symm

-- If the paths listed for the images of the edges do not backtrack, then the edge of `fs A C s` is
-- the first edge of the image of the oriented edge `s`.
public theorem dir_fs (hR : Reduced hm) (s : Sy n) :
    r.T.Dir (r.f (vt hm r s)) (r.f (vt hm r (flp s))) (ed hm (fs A C s)) := by
  obtain ⟨L, h1, h2⟩ := H.img hA s
  refine ((h1.geo ?_).1 _ L rfl).1
  rw [h2]
  refine chain_shift ?_ _
  split_ifs
  · exact chain_rv (hR _ (Nat.mod_lt _ hm))
  · exact hR _ (Nat.mod_lt _ hm)

private theorem der_iff (hR : Reduced hm) (s : Sy n) (e : FreeGroup (Fin n) × Fin (cm C)) :
    r.Der (vt hm r s) (ed hm s) e ↔ e = ed hm (fs A C s) := by
  have hj := joins (hm := hm) (r := r) s
  have hd := H.dir_fs hA hR s
  constructor
  · rintro ⟨y, h1, h2, h3⟩
    rw [h1.right_unique hj] at h3
    exact Tree.Dir.unique (T := r.T) ⟨h2, h3⟩ hd
  · rintro rfl
    exact ⟨_, hj, hd.1, hd.2⟩

-- Let the paths listed for the images of the edges not backtrack. An iterate of the derivative
-- merges the edges of two symbols with the same vertex if and only if the same iterate of `fs A C`
-- sends the two symbols to symbols with the same edge.
private theorem merge_iff (hR : Reduced hm) (k : ℕ) : ∀ s s' : Sy n, vt hm r s = vt hm r s' →
    (r.Merge k (vt hm r s) {ed hm s, ed hm s'} ↔
      ed hm ((fs A C)^[k] s) = ed hm ((fs A C)^[k] s')) := by
  induction k with
  | zero =>
    intro s s' _
    constructor
    · intro h; exact h _ (Or.inl rfl) _ (Or.inr rfl)
    · intro h
      simp only [Function.iterate_zero, id_eq] at h
      rintro e (rfl | rfl) e' (rfl | rfl)
      · rfl
      · exact h
      · exact h.symm
      · rfl
  | succ k ih =>
    intro s s' hs
    have h0 : vt hm r (fs A C s) = vt hm r (fs A C s') := by
      rw [H.vt_fs hA, H.vt_fs hA, hs]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih _ _ h0, H.vt_fs hA]
    have hds := H.der_iff hA hR s
    have hds' := H.der_iff hA hR s'
    rw [← hs] at hds'
    constructor
    · rintro ⟨I', -, h2, h3⟩
      obtain ⟨e₁, he₁, hd₁⟩ := h3 _ (Or.inl rfl)
      obtain ⟨e₂, he₂, hd₂⟩ := h3 _ (Or.inr rfl)
      rw [hds] at hd₁
      rw [hds'] at hd₂
      refine h2.mono ?_
      rintro e (rfl | rfl)
      · rwa [← hd₁]
      · rwa [← hd₂]
    · intro h
      refine ⟨_, ?_, h, ?_⟩
      · rintro e (rfl | rfl)
        · exact ((hds _).2 rfl).choose_spec.2.1
        · exact ((hds' _).2 rfl).choose_spec.2.1
      · rintro e (rfl | rfl)
        · exact ⟨_, Or.inl rfl, (hds _).2 rfl⟩
        · exact ⟨_, Or.inr rfl, (hds' _).2 rfl⟩

end Fits

-- Let `X` have at most `K` elements, and let `D (g, x) = (φ g * c x, δ x)` on `G × X`, where `φ` is
-- an automorphism of `G`. If some iterate of `D` identifies two points, then the `K`-th one does.
private theorem late_eq {G X : Type} [Group G] [Fintype X] (φ : G ≃* G) (c : X → G) (δ : X → X)
    {D : G × X → G × X} (hD : ∀ p, D p = (φ p.1 * c p.2, δ p.2)) {k K : ℕ}
    (hK : Fintype.card X ≤ K) {p q : G × X} (h : D^[k] p = D^[k] q) : D^[K] p = D^[K] q := by
  rcases Nat.le_total k K with h1 | h1
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Function.iterate_add_apply, Function.iterate_add_apply, h]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Function.iterate_add_apply, Function.iterate_add_apply] at h
    have hsnd : ∀ (l : ℕ) (p : G × X), (D^[l] p).2 = δ^[l] p.2 := by
      intro l
      induction l with
      | zero => exact fun _ => rfl
      | succ l ih => intro p; rw [Function.iterate_succ_apply, ih, hD, Function.iterate_succ_apply]
    have hper : ∀ x, δ^[K] x ∈ Function.periodicPts δ := by
      intro x
      rw [← Nat.add_sub_cancel' hK, Function.iterate_add_apply]
      exact Function.iterate_card_mem_periodicPts δ _
    set a := D^[K] p with ha
    set b := D^[K] q with hb
    have ha2 : a.2 ∈ Function.periodicPts δ := by
      rw [ha, hsnd]; exact hper _
    have hb2 : b.2 ∈ Function.periodicPts δ := by
      rw [hb, hsnd]; exact hper _
    have h2 : a.2 = b.2 := by
      have h3 : δ^[t] a.2 = δ^[t] b.2 :=
        (hsnd t a).symm.trans ((congrArg Prod.snd h).trans (hsnd t b))
      obtain ⟨P₁, hP₁, h4⟩ := ha2
      obtain ⟨P₂, hP₂, h5⟩ := hb2
      have h6 : t ≤ P₁ * P₂ * t := Nat.le_mul_of_pos_left _ (Nat.mul_pos hP₁ hP₂)
      have h7 := (h4.mul_const (P₂ * t)).eq
      have h8 := (h5.mul_const (P₁ * t)).eq
      rw [show P₁ * (P₂ * t) = (P₁ * P₂ * t - t) + t by
        rw [Nat.sub_add_cancel h6]; ring] at h7
      rw [show P₂ * (P₁ * t) = (P₁ * P₂ * t - t) + t by
        rw [Nat.sub_add_cancel h6]; ring] at h8
      rw [Function.iterate_add_apply] at h7 h8
      rw [← h7, ← h8, h3]
    have key : ∀ (l : ℕ) (g g' : G) (x : X), D^[l] (g, x) = D^[l] (g', x) → g = g' := by
      intro l
      induction l with
      | zero => intro g g' x h; exact congrArg Prod.fst h
      | succ l ih =>
        intro g g' x h
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, hD] at h
        exact φ.injective (mul_right_cancel (ih _ _ _ h))
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at h2
    subst h2
    rw [key t _ _ _ h]

/-- The oriented edge of a symbol, as an element and a type. -/
@[expose] public def oe (hm : 0 < cm C) (s : Sy n) : FreeGroup (Fin n) × (Fin (cm C) × Bool) :=
  (FreeGroup.mk s.1, idx hm s.2.1, s.2.2)

-- If the words in `A` represent the images of the generators under `φ`, the map on symbols is
-- equivariant on oriented edges, up to `φ`.
public theorem oe_fs {A : List (Word n)} (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i [])) :
    ∃ (c : Fin (cm C) × Bool → FreeGroup (Fin n)) (δ : Fin (cm C) × Bool → Fin (cm C) × Bool),
      ∀ s, oe hm (fs A C s) = (φ (oe hm s).1 * c (oe hm s).2, δ (oe hm s).2) := by
  let e : Fin (cm C) × Bool → Sy n := fun τ =>
    (if τ.2 then rv (cI C τ.1) else cI C τ.1).getD 0 s₀
  refine ⟨fun τ => FreeGroup.mk (e τ).1, fun τ => (idx hm (e τ).2.1, (e τ).2.2), fun s => ?_⟩
  have h1 : (sbst A s.1 ++ (e (oe hm s).2).1, (e (oe hm s).2).2) = fs A C s := rfl
  rw [← h1]
  simp only [oe, ← mul_mk, mk_sbst hA]

-- Symbols with the same vertex and the same edge have the same oriented edge.
public theorem oe_eq_of {s s' : Sy n} (h : vt hm r s = vt hm r s') (he : ed hm s = ed hm s') :
    oe hm s = oe hm s' := by
  simp only [ed, Prod.mk.injEq] at he
  obtain ⟨h1, h2⟩ := he
  simp only [vt, h1, h2] at h
  have h3 := Rep.org_inj h
  simp only [oe, h1, h2, h3]

namespace Fits

variable (H : Fits hm r) {A : List (Word n)}
  (hA : ∀ i : Fin n, φ (of i) = FreeGroup.mk (A.getD i []))
include H hA

-- Let the certificate fit, let the words in `A` represent the images of the generators, and let the
-- paths listed for the images of the edges not backtrack. The turn between the edges of two symbols
-- with the same vertex is legal if and only if the `2 * cm C`-th iterate of `fs A C` sends the
-- symbols to symbols with different edges.
public theorem legalTurn_iff (hR : Reduced hm) {s s' : Sy n} (hs : vt hm r s = vt hm r s') :
    r.LegalTurn (vt hm r s) (ed hm s) (ed hm s') ↔
      ed hm ((fs A C)^[2 * cm C] s) ≠ ed hm ((fs A C)^[2 * cm C] s') := by
  constructor
  · intro h h'
    exact h _ ((H.merge_iff hA hR _ s s' hs).2 h')
  · intro h k hk
    rw [H.merge_iff hA hR _ s s' hs] at hk
    apply h
    obtain ⟨c, δ, hc⟩ := oe_fs (C := C) (hm := hm) hA
    set D : FreeGroup (Fin n) × (Fin (cm C) × Bool) → FreeGroup (Fin n) × (Fin (cm C) × Bool) :=
      fun p => (φ p.1 * c p.2, δ p.2) with hD
    have hit : ∀ (l : ℕ) (s : Sy n), oe hm ((fs A C)^[l] s) = D^[l] (oe hm s) := by
      intro l
      induction l with
      | zero => exact fun _ => rfl
      | succ l ih => intro s; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply, hc]
    have hv : ∀ (l : ℕ), vt hm r ((fs A C)^[l] s) = vt hm r ((fs A C)^[l] s') := by
      intro l
      induction l with
      | zero => exact hs
      | succ l ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', H.vt_fs hA, H.vt_fs hA, ih]
    have h1 := oe_eq_of (hv k) hk
    rw [hit, hit] at h1
    have h2 := late_eq φ c δ (D := D) (fun _ => rfl) (K := 2 * cm C) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]) h1
    rw [← hit, ← hit] at h2
    simp only [oe, Prod.mk.injEq] at h2
    simp only [ed, Prod.mk.injEq]
    exact ⟨h2.1, h2.2.1⟩

end Fits

end MetaMathlibExt.FreeSplitting.Internal.Cert
