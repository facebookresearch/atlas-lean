/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.AffineReturn
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Registers
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Balls
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.IteratedDerivatives

/-!
# Runs of windows

Let `r` be a train track representative with `r.Bounded N` and at most `N / 2` orbits of edges.
Suppose that its map is injective on the image of its `N`-th iterate. Two sequences of edges, each
edge lying on the image of the previous one, bound a sequence of windows. If every window has at
most `M` vertices, and the registers in the first and in the last window are at most `B`, then the
registers in all windows are at most `runB n N M B`.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup MetaMathlibExt.FreeGroupOrbit.Internal

variable {n : ℕ}

namespace Rep

section Loops

variable {G : Type} [Group G] {α : G ≃* G} {J : Type} {r : Rep α J}

-- An edge on the image of a path lies on the image of an edge of the path.
public theorem exists_im {p q : r.V} {e : G × J} (he : e ∈ r.T.sep (r.f p) (r.f q)) :
    ∃ c ∈ r.T.sep p q, e ∈ r.im c := by
  revert he
  refine r.path_induction r.T q (fun p => e ∈ r.T.sep (r.f p) (r.f q) →
    ∃ c ∈ r.T.sep p q, e ∈ r.im c) ?_ ?_ p
  · intro he; rw [r.T.sep_self] at he; exact he.elim
  · intro x x' a hx ha ih he
    rcases r.T.sep_subset _ (r.f x') _ he with h | h
    · exact ⟨a, ha, by rwa [im_eq hx]⟩
    · obtain ⟨c, hc, hc'⟩ := ih h
      rw [hx.sep_eq ha] at hc
      exact ⟨c, hc.1, hc'⟩

-- An edge on the way from the image of `z` to an edge `b'` on the image of `b` lies on the image of
-- an edge on the way from `z` to `b`.
private theorem exists_back {z : r.V} {b b' c' : G × J} (hb : b' ∈ r.im b)
    (hc : c' ∈ r.T.sep (r.f z) (r.T.far (r.f z) b')) :
    ∃ c ∈ r.T.sep z (r.T.far z b), c' ∈ r.im c := by
  obtain ⟨u, hj, -, -, hu, -⟩ := Tree.ends_far (r.T.mem_sep_far z b)
  rw [im_eq hj] at hb
  have hfar : r.T.Btw (r.f u) (r.T.far (r.f z) b') (r.f (r.T.far z b)) :=
    btw_of_at hb (r.T.at_far _ _)
  rcases r.T.sep_subset _ (r.f u) _ hc with h | h
  · obtain ⟨c, hc, hc'⟩ := exists_im h
    exact ⟨c, hu hc, hc'⟩
  · exact ⟨b, r.T.mem_sep_far z b, by rw [im_eq hj]; exact hfar h⟩

-- If every element of `S (l + 1)` is related to an element of `S l`, then every element of `S k` is
-- the end of a chain through these sets.
private theorem exists_back_chain {β : Type} (S : ℕ → Set β) (R : β → β → Prop) :
    ∀ (k : ℕ) (c : β), c ∈ S k → (∀ l < k, ∀ c' ∈ S (l + 1), ∃ c ∈ S l, R c c') →
      ∃ cs : ℕ → β, cs k = c ∧ (∀ l ≤ k, cs l ∈ S l) ∧ ∀ l < k, R (cs l) (cs (l + 1)) := by
  intro k
  induction k with
  | zero =>
    intro c hc _
    exact ⟨fun _ => c, rfl, fun l hl => by rwa [Nat.le_zero.1 hl], fun l hl =>
      absurd hl (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro c hc hb
    obtain ⟨c₀, hc₀, hR⟩ := hb k (Nat.lt_succ_self _) c hc
    obtain ⟨cs, h1, h2, h3⟩ := ih c₀ hc₀ fun l hl => hb l (by omega)
    refine ⟨fun l => if l = k + 1 then c else cs l, by simp, fun l hl => ?_, fun l hl => ?_⟩
    · dsimp only
      split_ifs with h
      · rw [h]; exact hc
      · exact h2 l (by omega)
    · dsimp only
      rw [ite_eq_right (by omega : ¬ l = k + 1)]
      split_ifs with h
      · have : l = k := by omega
        rw [this, h1]; exact hR
      · exact h3 l (by omega)

namespace IsTrainTrack

variable (h : r.IsTrainTrack)
include h

-- Let the path from `z` to the far end of `c` be legal, and let `c'` lie on the image of `c` under
-- a train track map. Then the path from the image of `z` to the far end of `c'` is legal.
private theorem legal_step {z : r.V} {c c' : G × J} (hl : r.LegalPath z (r.T.far z c))
    (hc : c' ∈ r.im c) : r.LegalPath (r.f z) (r.T.far (r.f z) c') := by
  have h1 := (h.map hl).1
  obtain ⟨u, hj, -, -, hu, hu'⟩ := Tree.ends_far (r.T.mem_sep_far z c)
  have h2 := h.btw hl hu
  rw [im_eq hj] at hc
  have h3 : c' ∈ r.T.sep (r.f z) (r.f (r.T.far z c)) := by
    rw [h2.sep_eq]; exact Or.inr hc
  exact h1.sub_left (Tree.btw_far h3)

-- If the path from `z` to the far end of `c` is legal, and `c` is not at `z`, then the image of `c`
-- under a train track map does not pass the image of `z`.
private theorem not_vis {z : r.V} {c : G × J} (hl : r.LegalPath z (r.T.far z c))
    (hc : c ≠ r.T.dirE z c) : ¬ r.Vis c (r.f z) := by
  intro hv
  obtain ⟨u, hj, hu1, -, hu, -⟩ := Tree.ends_far (r.T.mem_sep_far z c)
  have huz : u ≠ z := by
    rintro rfl
    exact hc (Tree.dirE_self hj.at_left).symm
  rw [vis_iff hj] at hv
  have h2 := h.btw hl hu
  have h3 : r.f u = r.f z := h2.symm.antisymm hv.symm
  exact h.f_ne (hl.sub_left hu) huz.symm h3.symm

-- Let `b'` lie on the image of `b` under a train track map, and let its direction at the image of
-- `z` not be the derivative of the direction of `b` at `z`. Then the image of some edge on the path
-- from `z` to the far end of `b`, other than the one at `z`, passes the image of `z`, and no vertex
-- between the edge at `z` and this edge has the same image as `z`.
private theorem exists_first_visit {z : r.V} {b b' : G × J} (hb : b' ∈ r.im b)
    (hne : r.T.dirE (r.f z) b' ≠ r.drv z (r.T.dirE z b)) :
    ∃ c ∈ r.T.sep z (r.T.far z b), c ≠ r.T.dirE z b ∧ r.Vis c (r.f z) ∧
      ∀ w ∈ r.T.mid (r.T.dirE z b) c, r.f w ≠ r.f z := by
  obtain ⟨c₀, h1, h2, h3⟩ := h.exists_visit hb hne
  obtain ⟨c, ⟨hc, hcB, hv⟩, hmin⟩ := WellFounded.has_min
    (measure fun c => (r.T.sep z (r.T.far z c)).ncard).wf
    {c | c ∈ r.T.sep z (r.T.far z b) ∧ c ≠ r.T.dirE z b ∧ r.Vis c (r.f z)} ⟨c₀, h1, h2, h3⟩
  refine ⟨c, hc, hcB, hv, fun w hw hf => ?_⟩
  set B := r.T.dirE z b with hB
  have hcz : r.T.dirE z c = B := Tree.dirE_of_mem hc (Tree.dir_far z b)
  have hBz : r.T.Dir z (r.T.far z c) B := hcz ▸ Tree.dir_far z c
  have hcf : r.T.Dir (r.T.far z c) z c :=
    ⟨r.T.at_far z c, by rw [r.T.sep_comm]; exact r.T.mem_sep_far z c⟩
  have hin := (Tree.mid_iff hBz hcf).1 hw
  have hd := (hin.dirs hBz hcf).1
  set c' := r.T.dirE w B with hc'
  have hcs : c' ∈ r.T.sep z w := by rw [r.T.sep_comm]; exact hd.2
  have hfar : r.T.far z c' = w := Tree.far_eq hd.1 hcs
  refine hmin c' ⟨Tree.btw_far hc (hin.1 hcs), ?_, ?_⟩ ?_
  · intro hcB'
    have hBat : r.T.At B z := hBz.1
    rw [hcB'] at hfar
    have := h.ne_far hBat
    rw [hfar] at this
    exact this hf.symm
  · rw [vis_iff hd.1.joins_far, hf]; exact Tree.btw_left _ _
  · change (r.T.sep z (r.T.far z c')).ncard < (r.T.sep z (r.T.far z c)).ncard
    rw [hfar]
    refine Set.ncard_lt_ncard ⟨hin.1, fun h' => hin.2.2 ?_⟩ (r.T.sep_finite _ _)
    exact Tree.eq_of_sep_eq (Set.Subset.antisymm hin.1 h')

-- Under a train track map, the iterated images of the ends of an edge are joined by legal paths.
private theorem legal_iter {e : G × J} {x y : r.V} (he : r.T.Joins e x y) (t : ℕ) :
    r.LegalPath (r.f^[t] x) (r.f^[t] y) := by
  induction t with
  | zero =>
    intro u a b hu ha hb ha' hb'
    have h1 : r.T.Btw x u y := hu
    unfold Tree.Btw at h1
    rw [he.sep, Set.subset_singleton_iff_eq] at h1
    exfalso
    have h2 := hu.disjoint
    rcases h1 with h1 | h1
    · have := r.T.eq_of_sep_eq_empty h1
      subst this
      exact (Tree.Dir.ne ⟨ha, ha'⟩) rfl
    · rw [← he.sep] at h1
      have := Tree.eq_of_sep_eq h1
      subst this
      exact (Tree.Dir.ne ⟨hb, hb'⟩) rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h.map ih).1

-- Loops do not repeat. Follow a vertex `z` under a train track map, with edges `c l` for `l ≤ k`,
-- each on the image of the previous one. If `c k` is not at `r.f^[k] z`, but its image passes
-- `r.f^[k + 1] z`, then the pairs of `r.f^[l] z` and `c l` lie in different orbits.
private theorem loop_ne {k : ℕ} {z : r.V} {c : ℕ → G × J} (hc : ∀ l < k, c (l + 1) ∈ r.im (c l))
    (hk : c k ≠ r.T.dirE (r.f^[k] z) (c k)) (hv : r.Vis (c k) (r.f (r.f^[k] z)))
    {l₁ l₂ : ℕ} (h12 : l₁ < l₂) (h2k : l₂ ≤ k) {g : G} (hz : r.f^[l₂] z = g • r.f^[l₁] z)
    (hcg : c l₂ = (g * (c l₁).1, (c l₁).2)) : False := by
  have hf : ∀ (t : ℕ) (g : G) (x : r.V), ∃ g' : G, ∀ y, r.f^[t] (g • y) = g' • r.f^[t] y := by
    intro t g _
    induction t with
    | zero => exact ⟨g, fun y => rfl⟩
    | succ t ih =>
      obtain ⟨g', hg'⟩ := ih
      exact ⟨α g', fun y => by
        rw [Function.iterate_succ_apply', hg', r.f_smul, Function.iterate_succ_apply']⟩
  -- the edges stay on the iterated images of an edge
  have hon : ∀ (s t : ℕ), s + t ≤ k → ∀ x y, r.T.Joins (c s) x y →
      c (s + t) ∈ r.T.sep (r.f^[t] x) (r.f^[t] y) := by
    intro s t
    induction t with
    | zero => intro _ x y hj; rw [add_zero]; change _ ∈ r.T.sep x y; rw [hj.sep]; rfl
    | succ t ih =>
      intro hs x y hj
      have h1 := ih (by omega) x y hj
      obtain ⟨u, u', hu, -, -, hu1, hu2⟩ := Tree.exists_ends h1
      have h2 := h.legal_iter hj t
      have h3 := h.btw h2 hu1
      have h4 := h.btw h2 hu2
      have h5 := hc (s + t) (by omega)
      rw [im_eq hu] at h5
      rw [← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases Tree.btw_total h3 h4 with h6 | h6
      · rw [h6.sep_right] at h5; exact h4 h5.1
      · rw [r.T.sep_comm, h6.sep_right] at h5; exact h3 h5.1
  -- no pair is joined by a legal path
  have hnl : ∀ l ≤ k, ¬ r.LegalPath (r.f^[l] z) (r.T.far (r.f^[l] z) (c l)) := by
    intro l hl hleg
    have h1 : ∀ t, l + t ≤ k →
        r.LegalPath (r.f^[l + t] z) (r.T.far (r.f^[l + t] z) (c (l + t))) := by
      intro t
      induction t with
      | zero => intro _; exact hleg
      | succ t ih =>
        intro ht
        have := h.legal_step (ih (by omega)) (hc (l + t) (by omega))
        rwa [← Function.iterate_succ_apply' r.f] at this
    have h2 := h1 (k - l) (by omega)
    rw [Nat.add_sub_cancel' hl] at h2
    exact h.not_vis h2 hk hv
  -- the edge `c l₂` returns to the vertex at time `k + 1`
  set t := k + 1 - l₂ with ht
  set x := r.T.src (c l₁) with hx
  set y := r.T.tgt (c l₁) with hy
  have hj₁ : r.T.Joins (c l₁) x y := Or.inl ⟨rfl, rfl⟩
  have hj₂ : r.T.Joins (c l₂) (g • x) (g • y) := by rw [hcg]; exact hj₁.smul g
  have hret : r.T.Btw (r.f^[t] (g • x)) (r.f (r.f^[k] z)) (r.f^[t] (g • y)) := by
    have h1 := hon l₂ (k - l₂) (by omega) _ _ hj₂
    rw [Nat.add_sub_cancel' h2k] at h1
    obtain ⟨u, u', hu, -, -, hu1, hu2⟩ := Tree.exists_ends h1
    have h2 := h.legal_iter hj₂ (k - l₂)
    have h3 := h.btw h2 hu1
    have h4 := h.btw h2 hu2
    rw [vis_iff hu] at hv
    have ht' : t = k - l₂ + 1 := by omega
    rw [ht', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases Tree.btw_total h3 h4 with h6 | h6
    · exact h4.trans_left (h6.trans_right hv)
    · exact h3.trans_left (h6.trans_right hv.symm)
  obtain ⟨g', hg'⟩ := hf t g x
  have hret' : r.T.Btw (r.f^[t] x) (r.f^[l₁ + t] z) (r.f^[t] y) := by
    have h1 : r.f (r.f^[k] z) = g' • r.f^[l₁ + t] z := by
      rw [← Function.iterate_succ_apply' r.f, show k.succ = t + l₂ by omega,
        Function.iterate_add_apply, hz, hg', add_comm l₁ t, Function.iterate_add_apply]
    rw [hg', hg', h1] at hret
    intro e he
    have h2 := @hret (g' * e.1, e.2) (by rw [Tree.mem_sep_smul]; simpa using he)
    rw [Tree.mem_sep_smul] at h2
    simpa using h2
  refine hnl (l₁ + t) (by omega) ?_
  have h1 := hon l₁ t (by omega) x y hj₁
  exact (h.legal_iter hj₁ t).sub hret' (btw_of_at h1 (r.T.at_far _ _))

end IsTrainTrack

end Loops

section Bounds

/-- The bound for registers of illegal turns. -/
@[expose] public def illB (N : ℕ) : ℕ := (N + 2) ^ N * (2 * N + 2)

/-- The bound for registers after a short time. -/
@[expose] public def yngB (N K : ℕ) : ℕ := (N + 2) ^ N * (K + (2 * N + 2)) + illB N

/-- The bound for registers in the next window. -/
@[expose] public def imgB (N M K : ℕ) : ℕ := 2 * N + M * (4 * N + (N + 1) * K)

/-- The bound for registers at vertices that leave the windows. -/
@[expose] public def endB (N M Y : ℕ) : ℕ :=
  (N + 1) * (2 * N + (2 * imgB N M Y + illB N)) + Y

/-- The bound for registers inside loops. -/
@[expose] public def innB (n N M K : ℕ) : ℕ :=
  affineBound n N (endB N M (yngB N K) + K) + illB N

/-- The bound for the number of types of loops. -/
@[expose] public def cntB (n N M K : ℕ) : ℕ := N * N * (2 * n + 1) ^ (M * innB n N M K)

/-- The bound for the register at a vertex of a run whose step is not pure, in terms of the bound
`K` assumed for the windows so far. -/
@[expose] public def kickB (n N M K : ℕ) : ℕ :=
  (N + 2) ^ cntB n N M K * (K + (2 * N + 2)) + illB N

/-- The bound for registers at the start of a pure orbit after the loss of `L` illegal turns. -/
@[expose] public def levB (n N M B : ℕ) : ℕ → ℕ
  | 0 => imgB N M 0 + B
  | L + 1 => imgB N M (kickB n N M (levB n N M B L)) + kickB n N M (levB n N M B L)

/-- The bound for all registers of a run of windows, if `B` bounds those in the first and in the
last window. -/
@[expose] public def runB (n N M B : ℕ) : ℕ :=
  affineBound n N (endB N M (yngB N (levB n N M B M)) + kickB n N M (levB n N M B M) +
    levB n N M B M + B) + illB N

private theorem le_kickB (n N M K : ℕ) : K ≤ kickB n N M K := by
  unfold kickB
  have : 1 ≤ (N + 2) ^ cntB n N M K := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem levB_mono (n N M B : ℕ) : Monotone (levB n N M B) :=
  monotone_nat_of_le_succ fun _ => (le_kickB n N M _).trans (Nat.le_add_left _ _)

private theorem kickB_le_levB (n N M B L : ℕ) :
    kickB n N M (levB n N M B L) ≤ levB n N M B (L + 1) := Nat.le_add_left _ _

end Bounds

section Free

variable {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {J : Type} {r : Rep φ J} {N : ℕ}

/-- A run of windows: `r` is a train track representative with `r.Bounded N` and at most `N / 2`
orbits of edges, whose map is injective on the image of its `N`-th iterate. Up to the index `m`, the
edges `a (i + 1)` and `b (i + 1)` lie on the images of `a i` and `b i`, and there are at most `M`
vertices strictly between `a i` and `b i`. -/
public structure Run [Fintype J] (r : Rep φ J) (N M m : ℕ) (a b : ℕ → FreeGroup (Fin n) × J) :
    Prop where
  tt : r.IsTrainTrack
  bd : r.Bounded N
  card : 2 * Fintype.card J ≤ N
  inj : ∀ v w, r.f (r.f^[N] v) = r.f (r.f^[N] w) → r.f^[N] v = r.f^[N] w
  stepa : ∀ i < m, a (i + 1) ∈ r.im (a i)
  stepb : ∀ i < m, b (i + 1) ∈ r.im (b i)
  mid_le : ∀ i ≤ m, (r.T.mid (a i) (b i)).ncard ≤ M

-- The turn at `z` between `a i` and `b i` is legal.
private def LegAt (r : Rep φ J) (a b : ℕ → FreeGroup (Fin n) × J) (i : ℕ) (z : r.V) : Prop :=
  r.LegalTurn z (r.T.dirE z (a i)) (r.T.dirE z (b i))

-- The direction of `a i` at `z` is mapped to the direction of `a (i + 1)` at the image.
private def Pure (r : Rep φ J) (a : ℕ → FreeGroup (Fin n) × J) (i : ℕ) (z : r.V) : Prop :=
  r.T.dirE (r.f z) (a (i + 1)) = r.drv z (r.T.dirE z (a i))

-- The orbit of `v` from time `i` on is pure for `k` steps.
private def Life (r : Rep φ J) (a b : ℕ → FreeGroup (Fin n) × J) (i : ℕ) (v : r.V) (k : ℕ) : Prop :=
  ∀ l < k, Pure r a (i + l) (r.f^[l] v) ∧ Pure r b (i + l) (r.f^[l] v)

-- All legal vertices of the window at time `i` lie on pure orbits with starts bounded by `K`.
private def Good (r : Rep φ J) (a b : ℕ → FreeGroup (Fin n) × J) (K i : ℕ) : Prop :=
  ∀ z ∈ r.T.mid (a i) (b i), LegAt r a b i z → ∃ i₀ k v, i₀ + k = i ∧ r.f^[k] v = z ∧
    Life r a b i₀ v k ∧ r.T.regE v (a i₀) (b i₀) ≤ K

-- All vertices of the window at time `i` with an impure step to a legal vertex have registers at
-- most `K`.
private def Kick (r : Rep φ J) (a b : ℕ → FreeGroup (Fin n) × J) (K i : ℕ) : Prop :=
  ∀ z ∈ r.T.mid (a i) (b i), LegAt r a b (i + 1) (r.f z) → ¬ (Pure r a i z ∧ Pure r b i z) →
    r.T.regE z (a i) (b i) ≤ K

private theorem LegAt.symm {a b : ℕ → FreeGroup (Fin n) × J} {i : ℕ} {z : r.V}
    (h : LegAt r a b i z) :
    LegAt r b a i z := LegalTurn.symm h

private theorem LegAt.mem_mid {a b : ℕ → FreeGroup (Fin n) × J} {i : ℕ} {z : r.V}
    (h : LegAt r a b i z) : z ∈ r.T.mid (a i) (b i) := Tree.mem_mid.2 (LegalTurn.ne h)

private theorem Life.symm {a b : ℕ → FreeGroup (Fin n) × J} {i k : ℕ} {v : r.V}
    (h : Life r a b i v k) : Life r b a i v k := fun l hl => (h l hl).symm

private theorem Good.symm {a b : ℕ → FreeGroup (Fin n) × J} {K i : ℕ} (h : Good r a b K i) :
    Good r b a K i := by
  intro z hz hl
  rw [Tree.mid_comm] at hz
  obtain ⟨i₀, k, v, h1, h2, h3, h4⟩ := h z hz hl.symm
  exact ⟨i₀, k, v, h1, h2, h3.symm, by rwa [Tree.regE_comm]⟩

private theorem Kick.symm {a b : ℕ → FreeGroup (Fin n) × J} {K i : ℕ} (h : Kick r a b K i) :
    Kick r b a K i := by
  intro z hz hl hp
  rw [Tree.mid_comm] at hz
  rw [Tree.regE_comm]
  exact h z hz hl.symm fun h' => hp h'.symm

private theorem Good.mono {a b : ℕ → FreeGroup (Fin n) × J} {K K' i : ℕ} (h : Good r a b K i)
    (hK : K ≤ K') : Good r a b K' i := by
  intro z hz hl
  obtain ⟨i₀, k, v, h1, h2, h3, h4⟩ := h z hz hl
  exact ⟨i₀, k, v, h1, h2, h3, h4.trans hK⟩

private theorem Kick.mono {a b : ℕ → FreeGroup (Fin n) × J} {K K' i : ℕ} (h : Kick r a b K i)
    (hK : K ≤ K') : Kick r a b K' i := fun z hz hl hp => (h z hz hl hp).trans hK

private theorem Life.dirE {a b : ℕ → FreeGroup (Fin n) × J} {i k : ℕ} {v : r.V}
    (h : Life r a b i v k) {l : ℕ} (hl : l ≤ k) :
    r.T.dirE (r.f^[l] v) (a (i + l)) = r.drvs v (r.T.dirE v (a i)) l ∧
      r.T.dirE (r.f^[l] v) (b (i + l)) = r.drvs v (r.T.dirE v (b i)) l := by
  induction l with
  | zero => exact ⟨rfl, rfl⟩
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := h l (by omega)
    rw [Pure, h1] at h3
    rw [Pure, h2] at h4
    rw [Function.iterate_succ_apply']
    exact ⟨h3, h4⟩

private theorem Life.regE_eq {a b : ℕ → FreeGroup (Fin n) × J} {i k : ℕ} {v : r.V}
    (h : Life r a b i v k) {l : ℕ} (hl : l ≤ k) :
    r.T.regE (r.f^[l] v) (a (i + l)) (b (i + l)) =
      ((r.drvs v (r.T.dirE v (a i)) l).1⁻¹ * (r.drvs v (r.T.dirE v (b i)) l).1).norm := by
  rw [Tree.regE, (h.dirE hl).1, (h.dirE hl).2]

-- If the registers at the vertices between two edges are at most `K`, the distance of the two edges
-- in the group is at most `K` times the number of these vertices.
public theorem norm_path_le {K : ℕ} {a b : FreeGroup (Fin n) × J}
    (hK : ∀ v ∈ r.T.mid a b, r.T.regE v a b ≤ K) :
    (a.1⁻¹ * b.1).norm ≤ (r.T.mid a b).ncard * K := by
  generalize hm : (r.T.mid a b).ncard = m
  induction m using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    by_cases hab : a = b
    · subst hab
      rw [inv_mul_cancel, FreeGroup.norm_one]; exact Nat.zero_le _
    obtain ⟨x, y, h1, h2⟩ := r.T.exists_window a b
    set x₁ := r.T.far x a with hx₁
    have hj : r.T.Joins a x x₁ := h1.1.joins_far
    have hx₁y : x₁ ≠ y := by
      intro h'
      apply hab
      have h3 : r.T.Dir y x a := ⟨h' ▸ hj.symm.at_left, by
        rw [← h', hj.symm.sep]; rfl⟩
      exact h3.unique h2
    have hin : r.T.Inner x x₁ y := ⟨hj.btw_of_dir h1, hj.ne.symm, hx₁y⟩
    have hmid : x₁ ∈ r.T.mid a b := (Tree.mid_iff h1 h2).2 hin
    have e1 : r.T.dirE x₁ a = a := Tree.dirE_self hj.symm.at_left
    set c := r.T.dirE x₁ b with hc
    have hsub : r.T.mid c b ⊆ r.T.mid a b \ {x₁} := by
      intro w hw
      obtain ⟨h3, -, -, h4⟩ := Tree.mid_sub hmid (r.T.mem_sep_far x₁ b) hw
      exact ⟨h3, h4⟩
    have hcard : (r.T.mid c b).ncard + 1 ≤ m := by
      have h3 := Set.ncard_le_ncard hsub ((Tree.mid_finite a b).subset Set.sdiff_subset)
      have h4 := Set.ncard_sdiff_singleton_add_one hmid (Tree.mid_finite a b)
      omega
    have h3 := ih _ (by omega) (a := c) (fun v hv => by
      obtain ⟨h3, h4, -, -⟩ := Tree.mid_sub hmid (r.T.mem_sep_far x₁ b) hv
      rw [Tree.regE_congr h4 rfl]
      exact hK v h3) rfl
    have h4 := hK x₁ hmid
    rw [Tree.regE, e1, ← hc] at h4
    have h5 : a.1⁻¹ * b.1 = (a.1⁻¹ * c.1) * (c.1⁻¹ * b.1) := by group
    have h6 := Nat.mul_le_mul_right K hcard
    rw [Nat.succ_mul] at h6
    rw [h5]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    omega

namespace Run

-- In this namespace `a` and `b` give a run of windows.
variable [Fintype J] {M m : ℕ} {a b : ℕ → FreeGroup (Fin n) × J} (R : Run r N M m a b)
include R

private theorem symm : Run r N M m b a where
  tt := R.tt
  bd := R.bd
  card := R.card
  inj := R.inj
  stepa := R.stepb
  stepb := R.stepa
  mid_le i hi := by rw [Tree.mid_comm]; exact R.mid_le i hi

private theorem ill_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    r.illE (a j) (b j) ≤ r.illE (a i) (b i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (R.tt.illE_image_le (R.stepa j (by omega)) (R.stepb j (by omega))).trans (ih (by omega))

private theorem regE_le_ill {i : ℕ} {z : r.V} (h : ¬ LegAt r a b i z) :
    r.T.regE z (a i) (b i) ≤ illB N :=
  R.bd.norm_le_of_not_legal R.tt R.card (Tree.dirE_at _ _) (Tree.dirE_at _ _) h

-- An impure step to a legal vertex loses an illegal turn.
private theorem drop {i : ℕ} (hi : i < m) {z : r.V} (hz : z ∈ r.T.mid (a i) (b i))
    (hl : LegAt r a b (i + 1) (r.f z)) (hp : ¬ (Pure r a i z ∧ Pure r b i z)) :
    r.illE (a (i + 1)) (b (i + 1)) < r.illE (a i) (b i) := by
  have key : ∀ {a b : ℕ → FreeGroup (Fin n) × J}, Run r N M m a b → z ∈ r.T.mid (a i) (b i) →
      LegAt r a b (i + 1) (r.f z) → ¬ Pure r b i z →
      r.illE (a (i + 1)) (b (i + 1)) < r.illE (a i) (b i) := by
    intro a b R hz hl hp
    obtain ⟨c, hc, hcB, hv⟩ := R.tt.exists_visit (R.stepb i hi) hp
    exact R.tt.illE_drop (R.stepa i hi) (R.stepb i hi) hz hc hcB hv hl
  by_cases hb : Pure r b i z
  · have ha : ¬ Pure r a i z := fun ha => hp ⟨ha, hb⟩
    rw [illE_comm (a (i + 1)), illE_comm (a i)]
    exact key R.symm (by rwa [Tree.mid_comm]) hl.symm ha
  · exact key R hz hl hb

private theorem life_growth {i k : ℕ} {v : r.V} (h : Life r a b i v k) {l : ℕ} (hl : l ≤ k) :
    r.T.regE (r.f^[l] v) (a (i + l)) (b (i + l)) + (2 * N + 2) ≤
      (N + 2) ^ l * (r.T.regE v (a i) (b i) + (2 * N + 2)) := by
  rw [h.regE_eq hl]
  exact R.bd.norm_drvs_le R.tt (Tree.dirE_at _ _) (Tree.dirE_at _ _) l

private theorem life_affine {i k B : ℕ} {v : r.V} (h : Life r a b i v k)
    (h0 : r.T.regE v (a i) (b i) ≤ B)
    (hk : r.T.regE (r.f^[k] v) (a (i + k)) (b (i + k)) ≤ B) {l : ℕ} (hl : l ≤ k) :
    r.T.regE (r.f^[l] v) (a (i + l)) (b (i + l)) ≤ affineBound n N B := by
  rw [h.regE_eq le_rfl] at hk
  rw [h.regE_eq hl]
  exact R.bd.norm_drvs_le_affine R.tt R.card (Tree.dirE_at _ _) (Tree.dirE_at _ _) h0 hk hl

-- For a legal vertex of a window that satisfies `Good`, this vertex or all other vertices with the
-- same image have registers at most `yngB N K`.
private theorem others {K i : ℕ} (hg : Good r a b K i) {w : r.V} (hw : w ∈ r.T.mid (a i) (b i))
    (hl : LegAt r a b i w) : r.T.regE w (a i) (b i) ≤ yngB N K ∨
      ∀ v ∈ r.T.mid (a i) (b i), v ≠ w → r.f v = r.f w → r.T.regE v (a i) (b i) ≤ yngB N K := by
  -- the end of a short pure orbit has a bounded register
  have hshort : ∀ {i₀ k : ℕ} {v : r.V}, i₀ + k = i → Life r a b i₀ v k →
      r.T.regE v (a i₀) (b i₀) ≤ K → k ≤ N → r.T.regE (r.f^[k] v) (a i) (b i) ≤ yngB N K := by
    intro i₀ k v hik hlife hv hk
    have h1 := R.life_growth hlife le_rfl
    rw [hik] at h1
    have h2 : (N + 2) ^ k * (r.T.regE v (a i₀) (b i₀) + (2 * N + 2)) ≤
        (N + 2) ^ N * (K + (2 * N + 2)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hk) (by omega)
    unfold yngB
    omega
  obtain ⟨i₀, k, v, hik, hvw, hlife, hv⟩ := hg w hw hl
  rcases Nat.le_total k N with hk | hk
  · left; rw [← hvw]; exact hshort hik hlife hv hk
  · right
    intro w' hw' hne hf
    by_cases hl' : LegAt r a b i w'
    · obtain ⟨i₀', k', v', hik', hvw', hlife', hv'⟩ := hg w' hw' hl'
      rcases Nat.le_total k' N with hk' | hk'
      · rw [← hvw']; exact hshort hik' hlife' hv' hk'
      · exfalso
        apply hne
        have e1 : w = r.f^[N] (r.f^[k - N] v) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hk, hvw]
        have e2 : w' = r.f^[N] (r.f^[k' - N] v') := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hk', hvw']
        rw [e1, e2] at hf ⊢
        exact R.inj _ _ hf
    · exact (R.regE_le_ill hl').trans (Nat.le_add_left _ _)

-- The register of a legal vertex with an impure step is bounded, if the window satisfies `Good`,
-- and `Kick` in case the step loses an illegal turn.
private theorem impure {K K' i : ℕ} (hi : i < m) (hg : Good r a b K i)
    (hk : r.illE (a (i + 1)) (b (i + 1)) < r.illE (a i) (b i) → Kick r a b K' i) {w : r.V}
    (hw : w ∈ r.T.mid (a i) (b i)) (hl : LegAt r a b i w)
    (hp : ¬ (Pure r a i w ∧ Pure r b i w)) :
    r.T.regE w (a i) (b i) ≤ endB N M (yngB N K) + K' := by
  by_cases hl' : LegAt r a b (i + 1) (r.f w)
  · exact (hk (R.drop hi hw hl' hp) w hw hl' hp).trans (Nat.le_add_left _ _)
  · refine le_trans ?_ (Nat.le_add_right _ _)
    rcases R.others hg hw hl with h1 | h1
    · exact h1.trans (Nat.le_add_left _ _)
    · have h2 := R.bd.regE_le_image R.tt hw (R.stepa i hi) (R.stepb i hi) h1
      refine (h2.trans (Nat.mul_le_mul_left _ ?_)).trans (Nat.le_add_right _ _)
      have h3 := R.regE_le_ill hl'
      have h4 := Nat.mul_le_mul_right (4 * N + (N + 1) * yngB N K) (R.mid_le i hi.le)
      unfold imgB
      omega

-- Let `i ≤ m` and let `z` be a vertex between `a i` and `b i`. Let `c` be an edge on the path from
-- `z` to the far end of `b i`, and let `w` be a vertex between the first edge of this path and `c`.
-- Suppose that `r.f w` sees some edge on the image of each of these two edges in the same
-- direction, and that the other vertices of the window with the same image as `w` have registers at
-- most `yngB N K`. Then the register at `w` is at most `endB N M (yngB N K)`.
private theorem loop_end {K i : ℕ} (hi : i ≤ m) {z : r.V} (hz : z ∈ r.T.mid (a i) (b i))
    {c B' c' : FreeGroup (Fin n) × J} (hc : c ∈ r.T.sep z (r.T.far z (b i)))
    (hB : B' ∈ r.im (r.T.dirE z (b i))) (hc' : c' ∈ r.im c) {w : r.V}
    (hw : w ∈ r.T.mid (r.T.dirE z (b i)) c) (h0 : r.T.dirE (r.f w) B' = r.T.dirE (r.f w) c')
    (ho : ∀ v ∈ r.T.mid (a i) (b i), v ≠ w → r.f v = r.f w →
      r.T.regE v (a i) (b i) ≤ yngB N K) :
    r.T.regE w (a i) (b i) ≤ endB N M (yngB N K) := by
  have hsub : ∀ v ∈ r.T.mid (r.T.dirE z (b i)) c, v ∈ r.T.mid (a i) (b i) ∧
      r.T.regE v (r.T.dirE z (b i)) c = r.T.regE v (a i) (b i) := by
    intro v hv
    obtain ⟨h1, h2, h3, -⟩ := Tree.mid_sub hz hc hv
    exact ⟨h1, Tree.regE_congr h2 h3⟩
  have h1 := R.bd.regE_le_image R.tt hw hB hc' (K := yngB N K) fun v hv hne hf => by
    rw [(hsub v hv).2]; exact ho v (hsub v hv).1 hne hf
  rw [(hsub w hw).2, Tree.regE_eq_zero h0] at h1
  refine (h1.trans (Nat.mul_le_mul_left _ ?_)).trans (Nat.le_add_right _ _)
  have h2 : (r.T.mid (r.T.dirE z (b i)) c).ncard ≤ M :=
    (Set.ncard_le_ncard (fun v hv => (hsub v hv).1) (Tree.mid_finite _ _)).trans (R.mid_le i hi)
  have h4 := Nat.mul_le_mul_right (4 * N + (N + 1) * yngB N K) h2
  unfold imgB
  omega

private theorem legAt_step {i : ℕ} {v : r.V} (hp : Pure r a i v ∧ Pure r b i v) :
    LegAt r a b (i + 1) (r.f v) ↔ LegAt r a b i v := by
  unfold LegAt
  rw [hp.1, hp.2]
  exact ⟨R.tt.legal_of_drv (Tree.dirE_at _ _) (Tree.dirE_at _ _),
    R.tt.drv_legal (Tree.dirE_at _ _) (Tree.dirE_at _ _)⟩

private theorem life_legal {i k : ℕ} {v : r.V} (h : Life r a b i v k) {l : ℕ} (hl : l ≤ k) :
    LegAt r a b (i + l) (r.f^[l] v) ↔ LegAt r a b i v := by
  induction l with
  | zero => exact Iff.rfl
  | succ l ih =>
    rw [← ih (by omega), Function.iterate_succ_apply', ← add_assoc]
    exact R.legAt_step (h l (by omega))

-- The registers inside loops are bounded. Suppose `i₀ + k < m`. Let the steps of `v` be pure for
-- the times from `i₀` to `i₀ + k`, and let its turn at the end be legal. Let `cs l` be edges on the
-- paths from `r.f^[l] v` to the far ends of `b (i₀ + l)`, each on the image of the previous one,
-- such that the image of `cs k` passes `r.f^[k + 1] v`, but no vertex between the first edge of the
-- last path and `cs k` is mapped there. If `Good` holds up to the time `i₀ + k`, and `Kick` at the
-- earlier times at which an illegal turn is lost, then the registers at the vertices between the
-- first edges of these paths and `cs l` are at most `innB n N M K`.
private theorem loop_inner {K i₀ k : ℕ} (hi : i₀ + k < m) (hg : ∀ j ≤ i₀ + k, Good r a b K j)
    (hk : ∀ j < i₀ + k, r.illE (a (j + 1)) (b (j + 1)) < r.illE (a j) (b j) → Kick r a b K j)
    {v : r.V} (hlife : Life r a b i₀ v k) (hleg : LegAt r a b (i₀ + k) (r.f^[k] v))
    {cs : ℕ → FreeGroup (Fin n) × J}
    (hS : ∀ l ≤ k, cs l ∈ r.T.sep (r.f^[l] v) (r.T.far (r.f^[l] v) (b (i₀ + l))))
    (hcs : ∀ l < k, cs (l + 1) ∈ r.im (cs l)) (hv : r.Vis (cs k) (r.f (r.f^[k] v)))
    (hlast : ∀ w ∈ r.T.mid (r.T.dirE (r.f^[k] v) (b (i₀ + k))) (cs k),
      r.f w ≠ r.f (r.f^[k] v)) {l : ℕ} (hl : l ≤ k) {w : r.V}
    (hw : w ∈ r.T.mid (r.T.dirE (r.f^[l] v) (b (i₀ + l))) (cs l)) :
    r.T.regE w (a (i₀ + l)) (b (i₀ + l)) ≤ innB n N M K := by
  classical
  have hzmid : ∀ l ≤ k, r.f^[l] v ∈ r.T.mid (a (i₀ + l)) (b (i₀ + l)) := fun l hl =>
    ((R.life_legal hlife hl).2 ((R.life_legal hlife le_rfl).1 hleg)).mem_mid
  have hwmid := (Tree.mid_sub (hzmid l hl) (hS l hl) hw).1
  by_cases hwl : LegAt r a b (i₀ + l) w
  swap
  · exact (R.regE_le_ill hwl).trans (Nat.le_add_left _ _)
  obtain ⟨j₀, k₀, w₀, hj, hw₀, hlife₀, hreg₀⟩ := hg (i₀ + l) (by omega) w hwmid hwl
  -- follow `w` until it leaves the loop
  let Q : ℕ → Prop := fun t => l + t = k ∨
    ¬ (Pure r a (i₀ + l + t) (r.f^[t] w) ∧ Pure r b (i₀ + l + t) (r.f^[t] w)) ∨
    r.f^[t + 1] w ∉ r.T.mid (r.T.dirE (r.f^[l + t + 1] v) (b (i₀ + (l + t + 1)))) (cs (l + t + 1))
  have hex : ∃ t, Q t := ⟨k - l, Or.inl (by omega)⟩
  set t₁ := Nat.find hex with ht₁
  have hbefore : ∀ t < t₁, ¬ Q t := fun t ht => Nat.find_min hex ht
  have hlt : l + t₁ ≤ k := by
    by_contra hcon
    exact hbefore (k - l) (by omega) (Or.inl (by omega))
  have hin : ∀ t ≤ t₁, r.f^[t] w ∈
      r.T.mid (r.T.dirE (r.f^[l + t] v) (b (i₀ + (l + t)))) (cs (l + t)) := by
    intro t ht
    cases t with
    | zero => exact hw
    | succ t =>
      have := hbefore t (by omega)
      simp only [Q, not_or, not_not] at this
      exact this.2.2
  have hlife₁ : Life r a b j₀ w₀ (k₀ + t₁) := by
    intro s hs
    rcases Nat.lt_or_ge s k₀ with h1 | h1
    · exact hlife₀ s h1
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
      have := hbefore t (by omega)
      simp only [Q, not_or, not_not] at this
      have h2 := this.2.1
      rw [← hw₀, ← Function.iterate_add_apply, ← hj, add_comm t k₀, add_assoc] at h2
      exact h2
  have hidx : j₀ + (k₀ + t₁) = i₀ + (l + t₁) := by omega
  set w₁ := r.f^[t₁] w with hw₁
  have hw₁' : r.f^[k₀ + t₁] w₀ = w₁ := by rw [add_comm, Function.iterate_add_apply, hw₀]
  have hw₁in := hin t₁ le_rfl
  have hc₁ := hS (l + t₁) hlt
  have hw₁mid := (Tree.mid_sub (hzmid _ hlt) hc₁ hw₁in).1
  have hw₁leg : LegAt r a b (i₀ + (l + t₁)) w₁ := by
    have h1 := (R.life_legal hlife₁ (l := k₀) (by omega)).1 (by rw [hj, hw₀]; exact hwl)
    have h2 := (R.life_legal hlife₁ le_rfl).2 h1
    rwa [hidx, hw₁'] at h2
  have hBim : ∀ B, r.T.At B (r.f^[l + t₁] v) → r.drv (r.f^[l + t₁] v) B ∈ r.im B := fun B hB =>
    R.tt.drv_mem hB
  have hBat := Tree.dirE_at (T := r.T) (r.f^[l + t₁] v) (b (i₀ + (l + t₁)))
  -- the register at the end
  have hend : r.T.regE w₁ (a (i₀ + (l + t₁))) (b (i₀ + (l + t₁))) ≤ endB N M (yngB N K) + K := by
    rcases R.others (hg _ (by omega)) hw₁mid hw₁leg with h1 | h1
    · exact h1.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    have hQ : Q t₁ := Nat.find_spec hex
    by_cases hpure : l + t₁ < k ∧
        ¬ (Pure r a (i₀ + (l + t₁)) w₁ ∧ Pure r b (i₀ + (l + t₁)) w₁)
    · exact R.impure (by omega) (hg _ (by omega)) (hk _ (by omega)) hw₁mid hw₁leg hpure.2
    refine le_trans ?_ (Nat.le_add_right _ _)
    rcases Nat.lt_or_ge (l + t₁) k with hlk | hlk
    · have hp : Pure r a (i₀ + (l + t₁)) w₁ ∧ Pure r b (i₀ + (l + t₁)) w₁ := by
        by_contra hcon; exact hpure ⟨hlk, hcon⟩
      have hnot : r.f w₁ ∉ r.T.mid (r.T.dirE (r.f^[l + t₁ + 1] v) (b (i₀ + (l + t₁ + 1))))
          (cs (l + t₁ + 1)) := by
        rcases hQ with h2 | h2 | h2
        · omega
        · rw [add_assoc] at h2; exact (h2 hp).elim
        · rwa [Function.iterate_succ_apply' r.f t₁ w] at h2
      have hBnext : r.T.dirE (r.f^[l + t₁ + 1] v) (b (i₀ + (l + t₁ + 1))) =
          r.drv (r.f^[l + t₁] v) (r.T.dirE (r.f^[l + t₁] v) (b (i₀ + (l + t₁)))) := by
        rw [Function.iterate_succ_apply']; exact (hlife (l + t₁) hlk).2
      rw [hBnext, Tree.mem_mid, not_not] at hnot
      exact R.loop_end (by omega) (hzmid _ hlt) hc₁ (hBim _ hBat) (hcs _ hlk) hw₁in hnot h1
    · have hkeq : l + t₁ = k := by omega
      rw [hkeq] at hw₁in hc₁ hw₁mid h1 hBim hBat ⊢
      have hfne := hlast w₁ hw₁in
      -- an edge of the image of `cs k` at the image of the vertex
      obtain ⟨c', hc', hc'at⟩ : ∃ c' ∈ r.im (cs k), r.T.At c' (r.f (r.f^[k] v)) := by
        have hj : r.T.Joins (cs k) (r.T.src (cs k)) (r.T.tgt (cs k)) := Or.inl ⟨rfl, rfl⟩
        rcases eq_or_ne (r.f (r.f^[k] v)) (r.f (r.T.tgt (cs k))) with h2 | h2
        · have h3 : r.f (r.f^[k] v) ≠ r.f (r.T.src (cs k)) := by
            rw [h2]; exact (R.tt.ne hj).symm
          obtain ⟨d, hd⟩ := r.T.exists_dir h3
          refine ⟨d, ?_, hd.1⟩
          have := hd.2; rw [r.T.sep_comm] at this
          exact hv this
        · obtain ⟨d, hd⟩ := r.T.exists_dir h2
          refine ⟨d, ?_, hd.1⟩
          have h3 : r.T.Btw _ _ _ := hv.symm
          have := hd.2; rw [r.T.sep_comm] at this
          have h4 := h3 this
          rwa [r.T.sep_comm] at h4
      refine R.loop_end (by omega) (hzmid _ le_rfl) hc₁ (hBim _ hBat) hc' hw₁in ?_ h1
      exact (Tree.dir_of_at hfne (R.tt.drv_at hBat)).unique (Tree.dir_of_at hfne hc'at)
  have hfin := R.life_affine hlife₁ (B := endB N M (yngB N K) + K)
    (hreg₀.trans (Nat.le_add_left _ _)) (by rw [hidx, hw₁']; exact hend) (l := k₀) (by omega)
  rw [hj, hw₀] at hfin
  exact hfin.trans (Nat.le_add_right _ _)

-- In a window before the last one, the register at a vertex where the step of `b` is not pure is at
-- most `kickB n N M K`, if `Good` holds up to this window, and `Kick` for the earlier windows at
-- which an illegal turn is lost.
private theorem kick_b {K i : ℕ} (hi : i < m) (hg : ∀ j ≤ i, Good r a b K j)
    (hk : ∀ j < i, r.illE (a (j + 1)) (b (j + 1)) < r.illE (a j) (b j) → Kick r a b K j)
    {z : r.V} (hz : z ∈ r.T.mid (a i) (b i)) (hp : ¬ Pure r b i z) :
    r.T.regE z (a i) (b i) ≤ kickB n N M K := by
  classical
  by_cases hl : LegAt r a b i z
  swap
  · exact (R.regE_le_ill hl).trans (Nat.le_add_left _ _)
  obtain ⟨i₀, k, v, hik, hvz, hlife, hreg⟩ := hg i le_rfl z hz hl
  obtain ⟨c, hc, hcB, hv, hlast⟩ := R.tt.exists_first_visit (R.stepb i hi) hp
  subst hvz; subst hik
  obtain ⟨cs, hcsk, hS, hcs⟩ := exists_back_chain
    (fun l => r.T.sep (r.f^[l] v) (r.T.far (r.f^[l] v) (b (i₀ + l))))
    (fun c c' => c' ∈ r.im c) k c hc (fun l hl c' hc' => by
      rw [Function.iterate_succ_apply'] at hc'
      exact exists_back (R.stepb (i₀ + l) (by omega)) hc')
  subst hcsk
  have hinner : ∀ l ≤ k, ∀ w ∈ r.T.mid (r.T.dirE (r.f^[l] v) (b (i₀ + l))) (cs l),
      r.T.regE w (a (i₀ + l)) (b (i₀ + l)) ≤ innB n N M K := fun l hl' w hw =>
    R.loop_inner hi hg hk hlife hl hS hcs hv hlast hl' hw
  have hzmid : ∀ l ≤ k, r.f^[l] v ∈ r.T.mid (a (i₀ + l)) (b (i₀ + l)) := fun l hl' =>
    ((R.life_legal hlife hl').2 ((R.life_legal hlife le_rfl).1 hl)).mem_mid
  -- the type of the pair at time `l`
  set D := M * innB n N M K with hD
  have hnorm : ∀ l ≤ k,
      ((r.T.dirE (r.f^[l] v) (b (i₀ + l))).1⁻¹ * (cs l).1).norm ≤ D := by
    intro l hl'
    have hsub : ∀ w ∈ r.T.mid (r.T.dirE (r.f^[l] v) (b (i₀ + l))) (cs l),
        w ∈ r.T.mid (a (i₀ + l)) (b (i₀ + l)) ∧
        r.T.regE w (r.T.dirE (r.f^[l] v) (b (i₀ + l))) (cs l) =
          r.T.regE w (a (i₀ + l)) (b (i₀ + l)) := by
      intro w hw
      obtain ⟨h1, h2, h3, -⟩ := Tree.mid_sub (hzmid l hl') (hS l hl') hw
      exact ⟨h1, Tree.regE_congr h2 h3⟩
    refine (norm_path_le (r := r) (K := innB n N M K) fun w hw => ?_).trans ?_
    · rw [(hsub w hw).2]; exact hinner l hl' w hw
    · exact Nat.mul_le_mul_right _ ((Set.ncard_le_ncard (fun w hw => (hsub w hw).1)
        (Tree.mid_finite _ _)).trans (R.mid_le _ (by omega)))
  have := (MetaMathlibExt.FreeGroupBall.Internal.ball_finite n D).to_subtype
  have := Fintype.ofFinite {g : FreeGroup (Fin n) | g.norm ≤ D}
  choose s hs using fun l => exists_org (r := r) (Tree.dirE_at (T := r.T) (r.f^[l] v) (b (i₀ + l)))
  let ty : Fin (k + 1) → (Bool × J) × J × {g : FreeGroup (Fin n) | g.norm ≤ D} := fun l =>
    ((s l, (r.T.dirE (r.f^[(l : ℕ)] v) (b (i₀ + l))).2), (cs l).2,
      ⟨(r.T.dirE (r.f^[(l : ℕ)] v) (b (i₀ + l))).1⁻¹ * (cs l).1,
        hnorm l (Nat.lt_succ_iff.1 l.2)⟩)
  have hkcnt : k ≤ cntB n N M K := by
    by_contra hcon
    have hcard : Fintype.card ((Bool × J) × J × {g : FreeGroup (Fin n) | g.norm ≤ D}) <
        Fintype.card (Fin (k + 1)) := by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_bool]
      have h1 : Fintype.card {g : FreeGroup (Fin n) | g.norm ≤ D} ≤ (2 * n + 1) ^ D := by
        rw [← Nat.card_eq_fintype_card]
        exact MetaMathlibExt.FreeGroupBall.Internal.ncard_norm_le n D
      have h2 := R.card
      have h3 : 2 * Fintype.card J *
          (Fintype.card J * Fintype.card {g : FreeGroup (Fin n) | g.norm ≤ D}) ≤
          N * (N * (2 * n + 1) ^ D) :=
        Nat.mul_le_mul h2 (Nat.mul_le_mul (by omega) h1)
      rw [← mul_assoc N N] at h3
      unfold cntB at hcon
      rw [← hD] at hcon
      omega
    obtain ⟨p, q, hpq, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt ty hcard
    have key : ∀ p q : Fin (k + 1), (p : ℕ) < q → ty p = ty q → False := by
      intro p q hpq heq
      simp only [ty, Prod.mk.injEq, Subtype.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := heq
      set B := r.T.dirE (r.f^[(p : ℕ)] v) (b (i₀ + p)) with hB
      set B' := r.T.dirE (r.f^[(q : ℕ)] v) (b (i₀ + q)) with hB'
      have hcB' : cs k ≠ r.T.dirE (r.f^[k] v) (cs k) := by
        rw [Tree.dirE_of_mem hc (Tree.dir_far _ _)]; exact hcB
      refine R.tt.loop_ne hcs hcB' hv hpq (Nat.lt_succ_iff.1 q.2) (g := B'.1 * B.1⁻¹) ?_ ?_
      · have e1 := hs p
        have e2 := hs q
        rw [← hB] at e1
        rw [← hB', ← h1, ← h2] at e2
        rw [e1, e2, smul_smul]
        congr 1
        group
      · refine Prod.ext ?_ h3.symm
        change (cs q).1 = B'.1 * B.1⁻¹ * (cs p).1
        rw [mul_assoc, h4]; group
    rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h) : (p : ℕ) ≠ q) with h1 | h1
    · exact key p q h1 heq
    · exact key q p h1 heq.symm
  have h1 := R.life_growth hlife le_rfl
  have h2 : (N + 2) ^ k * (r.T.regE v (a i₀) (b i₀) + (2 * N + 2)) ≤
      (N + 2) ^ cntB n N M K * (K + (2 * N + 2)) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hkcnt) (by omega)
  unfold kickB
  omega

private theorem ill_le_M {i : ℕ} (hi : i ≤ m) : r.illE (a i) (b i) ≤ M :=
  (Set.ncard_le_ncard (t := r.T.mid (a i) (b i)) (fun _ hv => And.left hv)
    (Tree.mid_finite _ _)).trans (R.mid_le i hi)

-- The induction over the windows. If the registers in the first window are at most `B`, then all
-- windows satisfy `Good`, and all but the last one `Kick`, with bounds that depend on `B` and on
-- the number of illegal turns lost so far.
private theorem good_kick {B : ℕ} (hB : ∀ z ∈ r.T.mid (a 0) (b 0), r.T.regE z (a 0) (b 0) ≤ B)
    (i : ℕ)
    (hi : i ≤ m) :
    Good r a b (levB n N M B (r.illE (a 0) (b 0) - r.illE (a i) (b i))) i ∧
      (i < m → Kick r a b
        (kickB n N M (levB n N M B (r.illE (a 0) (b 0) - r.illE (a i) (b i)))) i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hι : ∀ j ≤ i, r.illE (a i) (b i) ≤ r.illE (a j) (b j) := fun j hj => R.ill_le hj hi
    have hι0 : ∀ j ≤ i, r.illE (a j) (b j) ≤ r.illE (a 0) (b 0) := fun j hj =>
      R.ill_le (Nat.zero_le j) (hj.trans hi)
    have hgood : Good r a b (levB n N M B (r.illE (a 0) (b 0) - r.illE (a i) (b i))) i := by
      cases i with
      | zero =>
        intro z hz _
        refine ⟨0, 0, z, rfl, rfl, fun l hl => absurd hl (Nat.not_lt_zero _), ?_⟩
        rw [Nat.sub_self]
        exact (hB z hz).trans (Nat.le_add_left _ _)
      | succ i =>
        obtain ⟨hg, hk⟩ := ih i (Nat.lt_succ_self i) (by omega)
        have hk := hk (by omega)
        have hle := hι i (by omega)
        have hle0 := hι0 i (by omega)
        intro z hz hl
        by_cases hex : ∃ v ∈ r.T.mid (a i) (b i), r.f v = z ∧ Pure r a i v ∧ Pure r b i v
        · obtain ⟨v, hv, rfl, hp⟩ := hex
          obtain ⟨i₀, k, v₀, h1, h2, h3, h4⟩ := hg v hv ((R.legAt_step hp).1 hl)
          refine ⟨i₀, k + 1, v₀, by omega, by rw [Function.iterate_succ_apply', h2], ?_,
            h4.trans (levB_mono _ _ _ _ (by omega))⟩
          intro l hl
          rcases Nat.lt_or_ge l k with h5 | h5
          · exact h3 l h5
          · have : l = k := by omega
            subst this
            rw [h1, h2]; exact hp
        · push Not at hex
          have himp : ∀ v ∈ r.T.mid (a i) (b i), r.f v = z → ¬ (Pure r a i v ∧ Pure r b i v) :=
            fun v hv hvz hp => hex v hv hvz hp.1 hp.2
          refine ⟨i + 1, 0, z, rfl, rfl, fun l hl => absurd hl (Nat.not_lt_zero _), ?_⟩
          by_cases hvis : ∃ v ∈ r.T.mid (a i) (b i), r.f v = z
          · obtain ⟨v, hv, hvz⟩ := hvis
            have hd := R.drop (by omega) hv (hvz.symm ▸ hl) (himp v hv hvz)
            have h1 := R.bd.regE_image_le R.tt (z := z) (R.stepa i (by omega))
              (R.stepb i (by omega)) fun w hw hwz => hk w hw (hwz.symm ▸ hl) (himp w hw hwz)
            refine h1.trans ?_
            refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
              (R.mid_le i (by omega))) _) ?_
            refine le_trans (Nat.le_add_right (imgB N M _) (kickB n N M (levB n N M B
              (r.illE (a 0) (b 0) - r.illE (a i) (b i))))) ?_
            exact levB_mono n N M B (show r.illE (a 0) (b 0) - r.illE (a i) (b i) + 1 ≤ _ by omega)
          · push Not at hvis
            have h1 := R.bd.regE_image_le R.tt (z := z) (K := 0) (R.stepa i (by omega))
              (R.stepb i (by omega)) fun w hw hwz => (hvis w hw hwz).elim
            refine h1.trans ?_
            refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
              (R.mid_le i (by omega))) _) ?_
            exact (Nat.le_add_right (imgB N M 0) B).trans (levB_mono n N M B (Nat.zero_le _))
    refine ⟨hgood, fun him => ?_⟩
    set K := levB n N M B (r.illE (a 0) (b 0) - r.illE (a i) (b i)) with hK
    have hg : ∀ j ≤ i, Good r a b K j := by
      intro j hj
      rcases Nat.lt_or_ge j i with h1 | h1
      · exact (ih j h1 (by omega)).1.mono (levB_mono _ _ _ _ (by have := hι j hj; omega))
      · have : j = i := by omega
        subst this; exact hgood
    have hk : ∀ j < i, r.illE (a (j + 1)) (b (j + 1)) < r.illE (a j) (b j) →
        Kick r a b K j := by
      intro j hj hd
      refine ((ih j hj (by omega)).2 (by omega)).mono ((kickB_le_levB _ _ _ _ _).trans
        (levB_mono _ _ _ _ ?_))
      have := hι (j + 1) (by omega)
      have := hι0 j (by omega)
      omega
    intro z hz _ hp
    by_cases hpb : Pure r b i z
    · have hpa : ¬ Pure r a i z := fun hpa => hp ⟨hpa, hpb⟩
      rw [Tree.regE_comm]
      exact R.symm.kick_b him (fun j hj => (hg j hj).symm) (fun j hj hd => by
        rw [illE_comm (b (j + 1)), illE_comm (b j)] at hd
        exact (hk j hj hd).symm) (by rwa [Tree.mid_comm]) hpa
    · exact R.kick_b him hg hk hz hpb

-- If the registers in the first and in the last window of a run are at most `B`, then those in all
-- its windows are at most `runB n N M B`.
public theorem regE_le_runB {B : ℕ}
    (h0 : ∀ z ∈ r.T.mid (a 0) (b 0), r.T.regE z (a 0) (b 0) ≤ B)
    (hm : ∀ z ∈ r.T.mid (a m) (b m), r.T.regE z (a m) (b m) ≤ B) {i : ℕ} (hi : i ≤ m)
    {z : r.V} (hz : z ∈ r.T.mid (a i) (b i)) :
    r.T.regE z (a i) (b i) ≤ runB n N M B := by
  classical
  by_cases hl : LegAt r a b i z
  swap
  · exact (R.regE_le_ill hl).trans (Nat.le_add_left _ _)
  set K := levB n N M B M with hK
  have hgk := R.good_kick h0
  have hgood : ∀ j ≤ m, Good r a b K j := fun j hj =>
    (hgk j hj).1.mono (levB_mono _ _ _ _ (by have := R.ill_le_M (Nat.zero_le m); omega))
  have hkick : ∀ j < m, r.illE (a (j + 1)) (b (j + 1)) < r.illE (a j) (b j) →
      Kick r a b (kickB n N M K + K) j := by
    intro j hj hd
    refine ((hgk j hj.le).2 hj).mono (((kickB_le_levB _ _ _ _ _).trans
      (levB_mono _ _ _ _ ?_)).trans (Nat.le_add_left _ _))
    have h1 := R.ill_le_M (Nat.zero_le m)
    have h2 := R.ill_le (Nat.zero_le j) hj.le
    omega
  obtain ⟨i₀, k, v, hik, hvz, hlife, hreg⟩ := hgood i hi z hz hl
  let Q : ℕ → Prop := fun t => i + t = m ∨
    ¬ (Pure r a (i + t) (r.f^[t] z) ∧ Pure r b (i + t) (r.f^[t] z))
  have hex : ∃ t, Q t := ⟨m - i, Or.inl (by omega)⟩
  set t₁ := Nat.find hex with ht₁
  have hbefore : ∀ t < t₁, ¬ Q t := fun t ht => Nat.find_min hex ht
  have hlt : i + t₁ ≤ m := by
    by_contra hcon
    exact hbefore (m - i) (by omega) (Or.inl (by omega))
  have hlife₁ : Life r a b i₀ v (k + t₁) := by
    intro s hs
    rcases Nat.lt_or_ge s k with h1 | h1
    · exact hlife s h1
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
      have := hbefore t (by omega)
      simp only [Q, not_or, not_not] at this
      have h2 := this.2
      rw [← hvz, ← Function.iterate_add_apply, ← hik, add_comm t k, add_assoc] at h2
      exact h2
  have hidx : i₀ + (k + t₁) = i + t₁ := by omega
  have hw₁ : r.f^[k + t₁] v = r.f^[t₁] z := by
    rw [add_comm, Function.iterate_add_apply, hvz]
  have hleg : LegAt r a b (i + t₁) (r.f^[t₁] z) := by
    have h1 := (R.life_legal hlife₁ (l := k) (by omega)).1 (by rw [hik, hvz]; exact hl)
    have h2 := (R.life_legal hlife₁ le_rfl).2 h1
    rwa [hidx, hw₁] at h2
  set E := endB N M (yngB N K) + kickB n N M K + K + B with hE
  have hend : r.T.regE (r.f^[t₁] z) (a (i + t₁)) (b (i + t₁)) ≤ E := by
    rcases Nat.lt_or_ge (i + t₁) m with h1 | h1
    · have hQ : Q t₁ := Nat.find_spec hex
      have hp : ¬ (Pure r a (i + t₁) (r.f^[t₁] z) ∧ Pure r b (i + t₁) (r.f^[t₁] z)) := by
        rcases hQ with h2 | h2
        · omega
        · exact h2
      have := R.impure h1 (hgood _ hlt) (hkick _ h1) hleg.mem_mid hleg hp
      omega
    · have h2 : i + t₁ = m := by omega
      rw [h2] at hleg ⊢
      have := hm _ hleg.mem_mid
      omega
  have hfin := R.life_affine hlife₁ (B := E) (by omega) (by rw [hidx, hw₁]; exact hend) (l := k)
    (by omega)
  rw [hik, hvz] at hfin
  exact hfin.trans (Nat.le_add_right _ _)

end Run

end Free

end Rep

end MetaMathlibExt.FreeSplitting.Internal
