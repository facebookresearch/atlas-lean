/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import MathlibExt.Data.Set.Density
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# A density-zero set of unavoidable cycle lengths (Erdős Problem 72)

We use two scales of nearly divisible lengths. In a graph expanding on small sets,
depth-first exploration cuts off a region of intermediate size attached to a path.
If the region is shallow, two of its many attachments have congruent positions on
the path. Otherwise we sample a geodesic at regular intervals: rapid growth puts
an attachment near each sample, and we can again match two residues. The modulus
in the first case is much larger than the sampling period in the second case.

For `k = 200 * 2^i`, keep the corresponding bands only up to the next order cutoff,
`4 * (2 * k)^12`. They contribute at most `2 * N / k` lengths below any `N`, so
their union has density zero. We also include all lengths up to the initial cutoff,
so a graph avoiding the chosen lengths at the initial scale is a forest. The edge
bound at scale `k` is `(2 - 4/k) * n` up to order `4 * k^12`. A smallest counterexample
at the next scale expands by a factor `1 + 1/k`, enabling the geometric argument above.
The proof therefore works with average degree at least four for all positive orders.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ZeroDensityCycleLengthsErdosProblem72Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #72, https://www.erdosproblems.com/72 (status PROVED).
UnsolvedMath record UM-30006711 (`EP-72`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Density is natural density (`Set.HasDensity`, MathlibExt). Average degree `≥ c` on `n` vertices is
`c n ≤ 2 |E(G)|`; cycles are `Walk.IsCycle`, whose lengths are at least `3`. Compared with the
formal-conjectures statement `ErdosProblems/72.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 72: there are a set `A ⊆ ℕ` of natural density `0` and a constant `c > 0` such
that every graph on sufficiently many vertices with average degree at least `c` (i.e.
`2 |E(G)| ≥ c |V(G)|`) contains a cycle whose length lies in `A`. -/
def zeroDensityUnavoidableCycleLengths : Prop :=
  ∃ A : Set ℕ, A.HasDensity 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ G : SimpleGraph (Fin n), c * n ≤ 2 * (G.edgeSet.ncard : ℝ) →
      ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ p.length ∈ A

open Finset SimpleGraph

section Exploration

variable {V : Type*} {G : SimpleGraph V} {S U : Finset V} {k B : ℕ}

-- Every small set grows by a factor of at least 1 + 1/k in one step.
private def Grows (G : SimpleGraph V) (S : Finset V) (k B : ℕ) : Prop :=
  ∀ X Y : Finset V, X.Nonempty → X ⊆ Y → Y ⊆ S → Y.card ≤ 4 * B →
    (∀ u ∈ X, ∀ v ∈ S, G.Adj u v → v ∈ Y) → (k + 1) * X.card < k * Y.card

-- A union of components of the graph on U.
private def Sealed (G : SimpleGraph V) (U T : Finset V) : Prop :=
  T ⊆ U ∧ ∀ u ∈ T, ∀ v ∈ U, G.Adj u v → v ∈ T

private lemma component_exists (G : SimpleGraph V) (hu : U.Nonempty) :
    ∃ T, T.Nonempty ∧ Sealed G U T ∧
      ∀ W, W.Nonempty → Sealed G T W → W = T := by
  classical
  let F := U.powerset.filter fun T => T.Nonempty ∧ Sealed G U T
  have h : U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hu,
    Subset.rfl, fun _ _ _ hv _ => hv⟩
  obtain ⟨T, hT, small⟩ := exists_min_image F Finset.card ⟨U, h⟩
  obtain ⟨ht, sub, closed⟩ := (mem_filter.mp hT).2
  refine ⟨T, ht, ⟨sub, closed⟩, ?_⟩
  rintro W hw ⟨ws, wc⟩
  have wu := ws.trans sub
  exact eq_of_subset_of_card_le ws (small W (mem_filter.mpr ⟨mem_powerset.mpr wu, hw,
    wu, fun a ha b hb e => wc _ ha _ (closed _ (ws ha) _ hb e) e⟩))

-- U lies off the stack path p. Every component of U touches the top x, and
-- vertices of U have no other exits except to vertices of the stack.
private structure Pocket (G : SimpleGraph V) (S U : Finset V) {x z : V}
    (p : G.Walk x z) : Prop where
  path : p.IsPath
  inside : U ⊆ S
  disj : ∀ u ∈ U, u ∉ p.support
  exits : ∀ u ∈ U, ∀ v ∈ S, G.Adj u v → v ∈ U ∨ v ∈ p.support
  touches : ∀ W, W.Nonempty → Sealed G U W → ∃ y ∈ W, G.Adj x y

private lemma touches_of_component [DecidableEq V] {T : Finset V} {x : V}
    (minimal : ∀ W, W.Nonempty → Sealed G T W → W = T) (hx : x ∈ T) :
    ∀ W, W.Nonempty → Sealed G (T.erase x) W → ∃ y ∈ W, G.Adj x y := by
  rintro W hw ⟨sub, closed⟩
  by_contra! no
  have eq := minimal W hw ⟨sub.trans (erase_subset ..), fun a ha b hb e =>
    closed a ha b (mem_erase.mpr ⟨by rintro rfl; exact no a ha e.symm, hb⟩) e⟩
  exact notMem_erase x T (sub (eq.symm ▸ hx))

private lemma exists_pocket (grow : Grows G S k B) (hs : S.Nonempty) (hb : 0 < B) :
    ∃ (U : Finset V) (x z : V) (p : G.Walk x z),
      Pocket G S U p ∧ B ≤ U.card ∧ U.card ≤ 2 * B := by
  classical
  let P (n : ℕ) := ∃ (U : Finset V) (x z : V) (p : G.Walk x z),
    Pocket G S U p ∧ B ≤ U.card ∧ U.card = n
  have start : ∃ n, P n := by
    obtain ⟨T, ht, ⟨ts, tc⟩, minimal⟩ := component_exists G hs
    have big : 4 * B < T.card := by
      by_contra! h
      have := grow T T ht Subset.rfl ts h tc
      rw [Nat.add_mul, one_mul] at this
      omega
    obtain ⟨x, hx⟩ := ht
    refine ⟨_, T.erase x, x, x, .nil, ⟨.nil, (erase_subset ..).trans ts, ?_, ?_,
      touches_of_component minimal hx⟩, ?_, rfl⟩
    · intro u hu; simpa using (mem_erase.mp hu).1
    · intro u hu v hv e
      by_cases h : v = x
      · simp [h]
      exact .inl (mem_erase.mpr ⟨h, tc _ (mem_of_mem_erase hu) _ hv e⟩)
    · rw [card_erase_of_mem hx]; omega
  obtain ⟨U, x, z, p, h, big, size⟩ := Nat.find_spec start
  refine ⟨U, x, z, p, h, big, ?_⟩
  obtain ⟨T, ht, hseal, minimal⟩ := component_exists G (card_pos.mp (hb.trans_le big))
  obtain ⟨y, hy, xy⟩ := h.touches T ht hseal
  -- A large component lets us push y. Otherwise discarding it shrinks U.
  have small : T.card ≤ B := by
    by_contra! large
    have next : Pocket G S (T.erase y) (p.cons xy.symm) := by
      refine ⟨h.path.cons (h.disj y (hseal.1 hy)),
        (erase_subset ..).trans (hseal.1.trans h.inside), ?_, ?_, touches_of_component minimal hy⟩
      · intro a ha
        simp [h.disj a (hseal.1 (mem_of_mem_erase ha)), (mem_erase.mp ha).1]
      · intro a ha b hb' e
        obtain ⟨_, at'⟩ := mem_erase.mp ha
        rcases h.exits _ (hseal.1 at') _ hb' e with bu | bp
        · by_cases by' : b = y
          · simp [by']
          exact .inl (mem_erase.mpr ⟨by', hseal.2 _ at' _ bu e⟩)
        · exact .inr (by simp [bp])
    have low := Nat.find_min' start (show P (T.erase y).card from
      ⟨_, _, _, _, next, by rw [card_erase_of_mem hy]; omega, rfl⟩)
    rw [card_erase_of_mem hy] at low
    have := card_le_card hseal.1
    omega
  by_contra! large
  have next : Pocket G S (U \ T) p := by
    refine ⟨h.path, sdiff_subset.trans h.inside,
      fun a ha => h.disj a (mem_sdiff.mp ha).1, ?_, ?_⟩
    · intro a ha b hb' e
      obtain ⟨au, off⟩ := mem_sdiff.mp ha
      exact (h.exits a au b hb' e).imp_left fun bu => mem_sdiff.mpr
        ⟨bu, fun bt => off (hseal.2 b bt a au e.symm)⟩
    · rintro W hw ⟨ws, wc⟩
      refine h.touches W hw ⟨ws.trans sdiff_subset, ?_⟩
      intro a ha b bu e
      obtain ⟨au, off⟩ := mem_sdiff.mp (ws ha)
      exact wc a ha b (mem_sdiff.mpr ⟨bu, fun bt => off (hseal.2 b bt a au e.symm)⟩) e
  have low := Nat.find_min' start (show P (U \ T).card from
    ⟨_, _, _, _, next, by rw [card_sdiff_of_subset hseal.1]; omega, rfl⟩)
  rw [card_sdiff_of_subset hseal.1] at low
  have := card_pos.mpr ht
  omega

end Exploration

section Geometry

variable {V : Type*} {G : SimpleGraph V} {S U : Finset V} {x z : V} {p : G.Walk x z}

private abbrev Region (U : Finset V) (x : V) : Set V := insert x (U : Set V)

private def root (U : Finset V) (x : V) : Region U x := ⟨x, Set.mem_insert ..⟩

private lemma Pocket.connected (h : Pocket G S U p) : (G.induce (Region U x)).Connected := by
  classical
  let H := G.induce (Region U x)
  let r := root U x
  have all (a : Region U x) : H.Reachable r a := by
    by_contra no
    let W := U.filter fun v => ∀ hv : v ∈ Region U x, ¬ H.Reachable r ⟨v, hv⟩
    have ne : W.Nonempty := by
      have au : a.val ∈ U := (Set.mem_insert_iff.mp a.prop).resolve_left fun e =>
        no (by have eq : r = a := Subtype.ext e.symm; rw [eq])
      exact ⟨a.val, mem_filter.mpr ⟨au, fun _ => no⟩⟩
    have closed : Sealed G U W := by
      refine ⟨filter_subset .., ?_⟩
      intro u hu v hv e
      obtain ⟨us, un⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨hv, fun vh hit => un (Set.mem_insert_of_mem _ us) ?_⟩
      exact hit.trans (Adj.reachable (show H.Adj ⟨v, vh⟩ ⟨u, _⟩ from e.symm))
    obtain ⟨y, hy, xy⟩ := h.touches W ne closed
    exact (mem_filter.mp hy).2 (Set.mem_insert_of_mem _ (closed.1 hy))
      (Adj.reachable (show H.Adj r ⟨y, _⟩ from xy))
  exact H.connected_iff_exists_forall_reachable.mpr ⟨r, all⟩

-- Join two disjoint paths by two edges. Either path may be a single vertex.
private lemma join_paths {a b : V} (q : G.Walk a b) (hp : p.IsPath) (hq : q.IsPath)
    (off : p.support.Disjoint q.support) (e : G.Adj z a) (f : G.Adj b x)
    (pos : 0 < p.length + q.length) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = p.length + q.length + 2 := by
  let t := p.append (q.cons e)
  have ht : t.IsPath := (Walk.isPath_append ..).mpr ⟨hp, by simpa, by simpa⟩
  have len : (t.concat f).length = p.length + q.length + 2 := by simp [t]; omega
  exact ⟨_, _, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    ⟨by simpa [Walk.dropLast_concat] using ht, by omega⟩, len⟩

private def Band (m r : ℕ) : Set ℕ :=
  {n | ∃ d : ℕ, 0 < d ∧ m * d ≤ n + r ∧ n ≤ m * d + r}

private def Meets (G : SimpleGraph V) (A : Set ℕ) : Prop :=
  ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length ∈ A

-- Use the geodesic between the two attachments and the intervening segment of the stack.
private lemma Pocket.cycle (h : Pocket G S U p) {a b : Region U x} {i j : ℕ}
    (hi : 0 < i) (ij : i ≤ j) (hj : j ≤ p.length)
    (ea : G.Adj a.val (p.getVert i)) (eb : G.Adj b.val (p.getVert j))
    (pos : 0 < j - i + (G.induce (Region U x)).dist a b) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧
      c.length = j - i + (G.induce (Region U x)).dist a b + 2 := by
  let s := (p.drop i).take (j - i)
  have sl : s.length = j - i := by simp [s, Walk.take_length, Walk.drop_length]; omega
  have es : G.Adj (p.drop i |>.getVert (j - i)) b.val := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le ij]; exact eb.symm
  obtain ⟨q, hq, lq⟩ := h.connected.exists_path_of_dist b a
  let f : G.induce (Region U x) →g G := (Embedding.induce (Region U x)).toHom
  have lt : (q.map f).length = (G.induce (Region U x)).dist a b := by
    rw [Walk.length_map, lq, dist_comm]
  have off : s.support.Disjoint (q.map f).support := by
    intro y hy yh
    rw [Walk.support_map] at yh
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp yh
    rw [show s = (p.drop i).take (j - i) from rfl, Walk.support_take] at hy
    obtain ⟨d, he, hd⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_of_mem_take hy)
    rw [Walk.drop_getVert] at he
    rw [Walk.drop_length] at hd
    change p.getVert (i + d) = v.val at he
    rcases Set.mem_insert_iff.mp v.prop with hx | hu
    · have zero := h.path.getVert_injOn (show i + d ≤ p.length by omega)
        (Nat.zero_le _) (he.trans (hx.trans p.getVert_zero.symm))
      omega
    · exact h.disj _ hu (he ▸ p.getVert_mem_support _)
  rw [← sl, ← lt] at pos ⊢
  exact join_paths (q.map f) ((h.path.drop i).take _) (hq.map (show Function.Injective f from
    Subtype.val_injective)) off es ea pos

private def Attached (p : G.Walk x z) (a : Region U x) (i : ℕ) : Prop :=
  0 < i ∧ i ≤ p.length ∧ G.Adj a.val (p.getVert i)

variable {m k B R : ℕ}

private lemma collision {α : Type*} [Fintype α] (hm : 0 < m) (many : m < Fintype.card α)
    (f : α → ℕ) : ∃ a b, a ≠ b ∧ f a ≡ f b [MOD m] := by
  let g (a : α) : Fin m := ⟨f a % m, Nat.mod_lt _ hm⟩
  obtain ⟨a, b, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa)
  exact ⟨a, b, ne, congrArg Fin.val eq⟩

private lemma Pocket.matched (h : Pocket G S U p) {a b : Region U x} {i j : ℕ}
    (ea : Attached p a i) (eb : Attached p b j) (eq : i ≡ j [MOD m])
    (ne : i ≠ j ∨ 0 < (G.induce (Region U x)).dist a b) :
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ ∃ d : ℕ, (i ≠ j → 0 < d) ∧
      c.length = m * d + (G.induce (Region U x)).dist a b + 2 := by
  wlog ij : i ≤ j generalizing a b i j
  · rw [dist_comm]
    obtain ⟨v, c, hc, d, pos, len⟩ := this eb ea eq.symm (.inl (by omega)) (by omega)
    exact ⟨v, c, hc, d, fun n => pos n.symm, len⟩
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' ij).mp eq
  obtain ⟨v, c, hc, len⟩ := h.cycle ea.1 ij eb.2.1 ea.2.2 eb.2.2 (by omega)
  refine ⟨v, c, hc, d, ?_, by rw [len, hd]⟩
  intro no
  by_contra! zero
  rw [show d = 0 by omega, mul_zero] at hd
  omega

-- In a shallow region all attachment points are at distance at most 2R.
private lemma Pocket.shallow (h : Pocket G S U p) (grow : Grows G S k B)
    (big : B ≤ U.card) (small : U.card ≤ 2 * B) (hm : 0 < m)
    (room : k * (m + 1) ≤ B) (space : m + 1 ≤ B)
    (shallow : ∀ a, (G.induce (Region U x)).dist (root U x) a ≤ R) :
    Meets G (Band m (2 * R + 2)) := by
  classical
  let Y := S.filter fun v => v ≠ x ∧ v ∉ U ∧ ∃ u ∈ U, G.Adj u v
  have many : m < Y.card := by
    by_contra! few
    let T := U ∪ Y ∪ ({x} ∩ S)
    have size : T.card ≤ U.card + (m + 1) := by
      have sz : (({x} : Finset V) ∩ S).card ≤ 1 := by
        simpa using card_le_card (inter_subset_left (s₁ := {x}) (s₂ := S))
      have := card_union_le (U ∪ Y) ({x} ∩ S)
      have := card_union_le U Y
      unfold T; omega
    have up := grow U T (card_pos.mp (by omega)) (subset_union_left.trans subset_union_left)
      (union_subset (union_subset h.inside (filter_subset ..)) inter_subset_right) (by omega)
    have ex : ∀ u ∈ U, ∀ v ∈ S, G.Adj u v → v ∈ T := by
      intro u hu v hv e
      by_cases vx : v = x
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_singleton.mpr vx, hv⟩)
      by_cases vu : v ∈ U
      · exact mem_union_left _ (mem_union_left _ vu)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, vx, vu, u, hu, e⟩))
    have bd := Nat.mul_le_mul_left k size
    rw [Nat.mul_add] at bd
    specialize up ex
    rw [Nat.add_mul, one_mul] at up
    omega
  have attach (v : Y) : ∃ (i : ℕ) (a : Region U x), p.getVert i = v.val ∧ Attached p a i := by
    obtain ⟨vs, vx, vu, u, hu, e⟩ := mem_filter.mp v.prop
    obtain ⟨i, hi, ip⟩ := Walk.mem_support_iff_exists_getVert.mp
      ((h.exits u hu _ vs e).resolve_left vu)
    refine ⟨i, ⟨u, Set.mem_insert_of_mem _ hu⟩, hi, ?_, ip, by simpa [hi]⟩
    exact Nat.pos_of_ne_zero fun eq => vx (hi.symm.trans (eq ▸ p.getVert_zero))
  choose i a val att using attach
  obtain ⟨v, w, ne, eq⟩ := collision hm (show m < Fintype.card Y by simpa) i
  have diff : i v ≠ i w := fun e => ne (Subtype.ext ((val v).symm.trans (e ▸ val w)))
  obtain ⟨u, c, hc, d, pos, len⟩ := h.matched (att v) (att w) eq (.inl diff)
  have bound := h.connected.dist_triangle (u := a v) (v := root U x) (w := a w)
  rw [dist_comm (u := a v) (v := root U x)] at bound
  specialize pos diff
  have := shallow (a v)
  have := shallow (a w)
  exact ⟨u, c, hc, d, pos, by omega, by omega⟩

-- Growth by 1 + 1/k per step gives a doubling every k steps.
private lemma doublings {t : ℕ} (hk : 0 < k) (f : ℕ → ℕ) (hf : 0 < f 0)
    (mono : Monotone f) (step : ∀ i < t * k, (k + 1) * f i < k * f (i + 1)) :
    2 ^ t ≤ f (t * k) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Nat.succ_mul] at step ⊢
    have prev := ih fun i hi => step i (by omega)
    have sum (j : ℕ) (hj : j ≤ k) : k * f (t * k) + j * f (t * k) ≤ k * f (t * k + j) := by
      induction j with
      | zero => simp
      | succ j ih' =>
        have h := step (t * k + j) (by omega)
        have := mono (show t * k ≤ t * k + j by omega)
        specialize ih' (by omega)
        rw [Nat.add_mul, one_mul, Nat.add_assoc (t * k) j 1] at h
        rw [Nat.succ_mul, ← add_assoc]
        omega
    have twice := sum k le_rfl
    rw [← Nat.mul_add] at twice
    have := Nat.le_of_mul_le_mul_left twice hk
    rw [pow_succ]; omega

private lemma Pocket.nearby (h : Pocket G S U p) (grow : Grows G S k B)
    (small : U.card ≤ 2 * B) (hk : 0 < k) {t : ℕ} (many : 2 * B < 2 ^ t)
    (a : Region U x) (far : t * k < (G.induce (Region U x)).dist a (root U x)) :
    ∃ (b : Region U x) (i : ℕ), Attached p b i ∧
      (G.induce (Region U x)).dist a b ≤ t * k := by
  classical
  let H := G.induce (Region U x)
  let D (l : ℕ) := U.filter fun v => ∃ hv : v ∈ Region U x, H.dist a ⟨v, hv⟩ ≤ l
  have sub (l : ℕ) : D l ⊆ U := filter_subset ..
  have ne (l : ℕ) : (D l).Nonempty := by
    have au : a.val ∈ U := (Set.mem_insert_iff.mp a.prop).resolve_left fun e => by
      have eq : a = root U x := Subtype.ext e
      rw [eq, dist_self] at far; omega
    exact ⟨a.val, mem_filter.mpr ⟨au, a.prop, by simp⟩⟩
  have mono : Monotone D := by
    intro i j ij u hu
    obtain ⟨us, uv, dis⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨us, uv, dis.trans ij⟩
  by_contra! no
  have step (i : ℕ) (hi : i < t * k) : (k + 1) * (D i).card < k * (D (i + 1)).card := by
    apply grow _ _ (ne i) (mono (Nat.le_succ _)) ((sub _).trans h.inside)
      ((card_le_card (sub _)).trans (by omega))
    intro u hu v vs e
    obtain ⟨us, uv, dis⟩ := mem_filter.mp hu
    have near (vv : v ∈ Region U x) : H.dist a ⟨v, vv⟩ ≤ i + 1 := by
      have edge : H.Adj ⟨u, uv⟩ ⟨v, vv⟩ := e
      exact (edge.reachable.dist_triangle_right a).trans
        (Nat.add_le_add dis (dist_eq_one_iff_adj.mpr edge).le)
    rcases h.exits _ us _ vs e with vu | vp
    · exact mem_filter.mpr ⟨vu, Set.mem_insert_of_mem _ vu, near _⟩
    obtain ⟨j, eq, jp⟩ := Walk.mem_support_iff_exists_getVert.mp vp
    by_cases j0 : j = 0
    · have vx := eq.symm.trans (j0 ▸ p.getVert_zero)
      clear eq
      subst v
      exact (not_lt_of_ge ((near (Set.mem_insert ..)).trans hi) far).elim
    have := no ⟨u, uv⟩ j ⟨Nat.pos_of_ne_zero j0, jp, by simpa [eq]⟩
    exact (not_lt_of_ge (dis.trans hi.le) this).elim
  have lower := doublings hk (fun i => (D i).card) (card_pos.mpr (ne _))
    (fun _ _ le => card_le_card (mono le)) step
  exact many.not_ge (lower.trans ((card_le_card (sub _)).trans small))

-- Distances along a geodesic are differences of the indices.
private lemma on_geodesic {a b : V} (q : G.Walk a b) (hq : q.length = G.dist a b)
    {i j : ℕ} (ij : i ≤ j) (hj : j ≤ q.length) :
    G.dist (q.getVert i) (q.getVert j) = j - i := by
  have l := dist_le (q.take i)
  have r := dist_le (q.drop j)
  have mid := dist_le ((q.drop i).take (j - i))
  rw [Walk.take_length, Walk.drop_length, Walk.drop_getVert, Nat.add_sub_of_le ij] at mid
  rw [Walk.take_length] at l
  rw [Walk.drop_length] at r
  have := (q.take i).reachable.dist_triangle_left b
  have := (q.drop j).reachable.dist_triangle_right (q.getVert i)
  omega

-- Sample a geodesic at m, 2m, …, (m+1)m. The matched attachments need not
-- occur in the same order on the stack as on the geodesic; either order adds
-- a multiple of m. They may even be at the same stack vertex.
private lemma Pocket.deep (h : Pocket G S U p) (grow : Grows G S k B)
    (small : U.card ≤ 2 * B) (hk : 0 < k) {t : ℕ} (many : 2 * B < 2 ^ t)
    (room : 2 * (t * k) < m) (u : Region U x)
    (deep : m * (m + 1) < (G.induce (Region U x)).dist (root U x) u) :
    Meets G (Band m (2 * (t * k) + 2)) := by
  let H := G.induce (Region U x)
  let r := root U x
  obtain ⟨q, len⟩ := h.connected.exists_walk_length_eq_dist r u
  let d (i : Fin (m + 1)) := m * (i.val + 1)
  have bd (i) : d i ≤ q.length := (Nat.mul_le_mul_left m i.isLt).trans (len.symm ▸ deep.le)
  have sample (i) : ∃ (b : Region U x) (j : ℕ), Attached p b j ∧
      H.dist (q.getVert (d i)) b ≤ t * k := by
    apply h.nearby grow small hk many
    have a := on_geodesic q len (Nat.zero_le _) (bd i)
    rw [Walk.getVert_zero, Nat.sub_zero] at a
    rw [dist_comm, a]
    unfold d; rw [Nat.mul_add, mul_one]; omega
  choose b j att near using sample
  obtain ⟨i, l, ne, eq⟩ := collision (show 0 < m by omega)
    (show m < Fintype.card (Fin (m + 1)) by simp) j
  wlog il : i < l generalizing i l
  · exact this l i ne.symm eq.symm (by omega)
  have dl : d i + m ≤ d l := by
    unfold d; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have diff := on_geodesic q len (show d i ≤ d l by omega) (bd l)
  have ni := near i
  have nl := near l
  unfold H at ni nl
  have lo := h.connected.dist_triangle (u := q.getVert (d i)) (v := b i) (w := q.getVert (d l))
  have lo' := h.connected.dist_triangle (u := b i) (v := b l) (w := q.getVert (d l))
  rw [dist_comm (u := b l)] at lo'
  have hi := h.connected.dist_triangle (u := b i) (v := q.getVert (d i)) (w := b l)
  rw [dist_comm (u := b i) (v := q.getVert (d i))] at hi
  have hi' := h.connected.dist_triangle (u := q.getVert (d i)) (v := q.getVert (d l)) (w := b l)
  obtain ⟨v, c, hc, a, _, cl⟩ := h.matched (att i) (att l) eq (.inr (by omega))
  have delta : d l - d i = m * (l.val - i.val) := by
    unfold d; rw [← Nat.mul_sub, Nat.add_sub_add_right]
  refine ⟨v, c, hc, a + (l.val - i.val), by omega, ?_, ?_⟩ <;> rw [mul_add, ← delta] <;> omega

end Geometry

/-! ### The two moduli and their density cost -/

-- The parameters depend on the reciprocal k of the expansion rate. We only
-- need the band widths to be O(1/k) times the respective moduli.
private def sizeLimit (k : ℕ) := 4 * k ^ 12

private def bands (k : ℕ) :=
  Band (k ^ 4) (2 * (16 * k * k) + 2) ∪
  Band (k ^ 10) (2 * (k ^ 4 * (k ^ 4 + 1)) + 2)

private lemma width_bounds {k : ℕ} (hk : 200 ≤ k) :
    2 * k * (2 * (2 * (16 * k * k) + 2) + 1) ≤ k ^ 4 ∧
    2 * k * (2 * (2 * (k ^ 4 * (k ^ 4 + 1)) + 2) + 1) ≤ k ^ 10 := by
  have up (i j : ℕ) (hij : i ≤ j) := Nat.pow_le_pow_right (show 0 < k by omega) hij
  have lift (i : ℕ) : 200 * k ^ i ≤ k ^ (i + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hk
  constructor
  · linarith only [up 1 3 (by decide), show 200 * k ^ 3 ≤ k ^ 4 from lift 3,
      Nat.zero_le (k ^ 3)]
  · linarith only [up 1 9 (by decide), up 5 9 (by decide),
      show 200 * k ^ 9 ≤ k ^ 10 from lift 9, Nat.zero_le (k ^ 9)]

private lemma meets_bands {V : Type*} {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hk : 200 ≤ k) (hs : S.Nonempty) (grow : Grows G S k (k ^ 12)) :
    Meets G (bands k) := by
  have kp : 0 < k := by omega
  have many : 2 * k ^ 12 < 2 ^ (16 * k) := by
    rw [mul_comm 16, pow_mul]
    calc
      2 * k ^ 12 < k ^ 4 * k ^ 12 := by
        gcongr
        exact lt_of_lt_of_le (show 2 < k by omega) (Nat.le_self_pow (by decide) k)
      _ = k ^ 16 := (pow_add k 4 12).symm
      _ ≤ (2 ^ k) ^ 16 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  obtain ⟨U, x, z, p, h, big, small⟩ := exists_pocket grow hs (by positivity)
  by_cases shallow : ∀ a, (G.induce (Region U x)).dist (root U x) a ≤ k ^ 4 * (k ^ 4 + 1)
  · have bound : k * (k ^ 10 + 1) ≤ k ^ 12 := by
      have le : k ≤ k ^ 11 := Nat.le_self_pow (by decide) _
      have up := Nat.mul_le_mul_right (k ^ 11) hk
      nlinarith only [up, le, Nat.zero_le (k ^ 11)]
    have space : k ^ 10 + 1 ≤ k ^ 12 := (Nat.le_mul_of_pos_left _ kp).trans bound
    obtain ⟨v, c, hc, len⟩ := h.shallow grow big small (by positivity) bound space shallow
    exact ⟨v, c, hc, .inr len⟩
  · push Not at shallow
    obtain ⟨u, deep⟩ := shallow
    have room : 2 * (16 * k * k) < k ^ 4 := by
      have := (Nat.le_mul_of_pos_left _ (show 0 < 2 * k by omega)).trans (width_bounds hk).1
      omega
    obtain ⟨v, c, hc, len⟩ := h.deep grow small kp many room u deep
    exact ⟨v, c, hc, .inl len⟩

-- Up to N we need only count the intervals about the first floor(2N/m)
-- positive multiples. This avoids an additive rounding error in each band.
private lemma band_count {k m r : ℕ} (hk : 0 < k) (cost : 2 * k * (2 * r + 1) ≤ m)
    (N : ℕ) : k * (Band m r ∩ Set.Iio N).ncard ≤ N := by
  classical
  have hm : 0 < m := lt_of_lt_of_le (by positivity) cost
  have rle : 2 * r ≤ m := by
    have := (Nat.le_mul_of_pos_left _ (show 0 < 2 * k by positivity)).trans cost
    omega
  let D := Icc 1 (2 * N / m)
  let I (d : ℕ) := Icc (m * d - r) (m * d + r)
  have cover : Band m r ∩ Set.Iio N ⊆ (↑(D.biUnion I) : Set ℕ) := by
    rintro n ⟨⟨d, dp, lo, hi⟩, hn⟩
    change n < N at hn
    have := Nat.le_mul_of_pos_right m dp
    refine mem_biUnion.mpr ⟨d, mem_Icc.mpr ⟨dp, (Nat.le_div_iff_mul_le hm).mpr ?_⟩,
      mem_Icc.mpr ⟨by omega, hi⟩⟩
    rw [mul_comm]; omega
  have count : (Band m r ∩ Set.Iio N).ncard ≤ 2 * N / m * (2 * r + 1) := by
    have sz := Set.ncard_le_ncard cover
    rw [Set.ncard_coe_finset] at sz
    refine sz.trans (card_biUnion_le.trans ?_)
    calc
      ∑ d ∈ D, (I d).card ≤ ∑ _d ∈ D, (2 * r + 1) := by
        apply sum_le_sum
        intro d _
        rw [show I d = _ from rfl, Nat.card_Icc]; omega
      _ = _ := by simp [D, Nat.card_Icc]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ ≤ 2 * (k * (2 * N / m * (2 * r + 1))) := by gcongr
    _ = 2 * N / m * (2 * k * (2 * r + 1)) := by ring
    _ ≤ 2 * N / m * m := Nat.mul_le_mul_left _ cost
    _ ≤ _ := Nat.div_mul_le_self _ _

private def scale (i : ℕ) := 200 * 2 ^ i

private lemma scale_large (i : ℕ) : 200 ≤ scale i ∧ i < scale i := by
  have := Nat.lt_two_pow_self (n := i)
  unfold scale; omega

private lemma scale_succ (i : ℕ) : scale (i + 1) = 2 * scale i := by
  unfold scale; ring

private def cutoff (i : ℕ) := sizeLimit (scale i)

private lemma cutoff_mono : Monotone cutoff := by
  intro i j h
  unfold cutoff sizeLimit scale
  gcongr

private def tailBands (i : ℕ) : Set ℕ :=
  {n | ∃ j ≥ i, n ∈ bands (scale j) ∧ n ≤ cutoff (j + 1)}

private def lengths : Set ℕ := Set.Iic (cutoff 0) ∪ tailBands 0

private lemma bands_count (i N : ℕ) :
    scale i * (bands (scale i) ∩ Set.Iio N).ncard ≤ 2 * N := by
  have hk := (scale_large i).1
  obtain ⟨a, b⟩ := width_bounds hk
  rw [bands, Set.union_inter_distrib_right]
  apply (Nat.mul_le_mul_left _ (Set.ncard_union_le ..)).trans
  rw [mul_add, two_mul N]
  exact Nat.add_le_add (band_count (by omega) a N) (band_count (by omega) b N)

-- The geometric tail costs at most twice the first term. For i ≥ 2N,
-- integrality of the count makes every term zero.
private lemma tail_count (i N : ℕ) :
    scale i * (tailBands i ∩ Set.Iio N).ncard ≤ 4 * N := by
  generalize eq : 2 * N - i = d
  induction d generalizing i with
  | zero =>
    have empty : tailBands i ∩ Set.Iio N = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro n ⟨⟨j, hj, hb, _⟩, hn⟩
      have ne : (bands (scale j) ∩ Set.Iio N).Nonempty := ⟨n, hb, hn⟩
      have pos := (Set.ncard_pos (s := bands (scale j) ∩ Set.Iio N)).mpr ne
      have le := (Nat.le_mul_of_pos_right (scale j) pos).trans (bands_count j N)
      have := (scale_large j).2
      omega
    simp [empty]
  | succ d ih =>
    have next := ih (i + 1) (by omega)
    rw [scale_succ, mul_assoc] at next
    have sub : tailBands i ∩ Set.Iio N ⊆
        (bands (scale i) ∩ Set.Iio N) ∪ (tailBands (i + 1) ∩ Set.Iio N) := by
      rintro n ⟨⟨j, hj, hb, hc⟩, hn⟩
      rcases hj.eq_or_lt with rfl | lt
      · exact .inl ⟨hb, hn⟩
      · exact .inr ⟨⟨j, lt, hb, hc⟩, hn⟩
    have le := Nat.mul_le_mul_left (scale i)
      ((Set.ncard_le_ncard sub).trans (Set.ncard_union_le ..))
    rw [mul_add] at le
    have := bands_count i N
    omega

private lemma lengths_density : lengths.HasDensity 0 := by
  rw [Set.hasDensity_nat_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi⟩ := exists_nat_gt (8 / ε)
  have ip : 0 < (scale i : ℝ) := by exact_mod_cast (scale_large i).2.trans_le' (Nat.zero_le _)
  have tiny : (4 : ℝ) / scale i < ε / 2 := by
    have h := (div_lt_iff₀ hε).mp (hi.trans (Nat.cast_lt.mpr (scale_large i).2))
    rw [div_lt_iff₀ ip]; linarith
  have small := tendsto_const_div_atTop_nhds_zero_nat ((cutoff i : ℝ) + 1)
  filter_upwards [small.eventually (gt_mem_nhds (half_pos hε)), Filter.eventually_gt_atTop 0]
    with N hN pos
  have sub : lengths ∩ Set.Iio N ⊆ Set.Iic (cutoff i) ∪ (tailBands i ∩ Set.Iio N) := by
    rintro n ⟨(hn | ⟨j, _, hb, hc⟩), lt⟩
    · exact .inl ((Set.mem_Iic.mp hn).trans (cutoff_mono (Nat.zero_le _)))
    rcases lt_or_ge j i with ji | ji
    · exact .inl (hc.trans (cutoff_mono ji))
    · exact .inr ⟨⟨j, ji, hb, hc⟩, lt⟩
  have count := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le ..)
  rw [Set.ncard_Iic_nat] at count
  have np : 0 < (N : ℝ) := by positivity
  have tail : ((tailBands i ∩ Set.Iio N).ncard : ℝ) / N ≤ 4 / scale i := by
    rw [div_le_div_iff₀ np ip, mul_comm]
    exact_mod_cast tail_count i N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) np.le)
  push_cast
  rw [add_div]
  linarith

/-! ### Edge bounds for graphs avoiding the chosen lengths -/

section EdgeBounds

variable {V : Type} {G : SimpleGraph V}

private lemma avoids_induce (free : ¬ Meets G lengths) (S : Finset V) :
    ¬ Meets (G.induce (S : Set V)) lengths := by
  rintro ⟨v, c, hc, len⟩
  let f : G.induce (S : Set V) →g G := (Embedding.induce _).toHom
  exact free ⟨_, c.map f, hc.map (show Function.Injective f from Subtype.val_injective),
    by simpa using len⟩

-- All edges lost on deleting X are counted in the induced graph on Y.
private lemma edge_split [Finite V] (G : SimpleGraph V) [DecidableEq V] (X Y S : Finset V)
    (xy : X ⊆ Y) (closed : ∀ u ∈ X, ∀ v ∈ S, G.Adj u v → v ∈ Y) :
    (G.induce (S : Set V)).edgeSet.ncard ≤
      (G.induce (↑(S \ X) : Set V)).edgeSet.ncard + (G.induce (Y : Set V)).edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let E (T : Finset V) := G.edgeFinset.filter fun e => e.toFinset ⊆ T
  have count (T : Finset V) : (G.induce (T : Set V)).edgeSet.ncard = (E T).card := by
    unfold E
    rw [card_filter_edgeFinset_toFinset_subset, Set.ncard_eq_toFinset_card']
    rfl
  rw [count, count, count]
  refine (card_le_card ?_).trans (card_union_le ..)
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨mem, sub⟩ := mem_filter.mp he
    have adj : G.Adj a b := mem_edgeFinset.mp mem
    have pair (T : Finset V) : s(a, b).toFinset ⊆ T ↔ a ∈ T ∧ b ∈ T := by
      simp [Sym2.toFinset_mk_eq, insert_subset_iff]
    obtain ⟨as', bs⟩ := (pair S).mp sub
    by_cases ax : a ∈ X
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem, (pair _).mpr ⟨xy ax, closed a ax b bs adj⟩⟩)
    by_cases bx : b ∈ X
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem, (pair _).mpr ⟨closed b bx a as' adj.symm, xy bx⟩⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem, (pair _).mpr ⟨mem_sdiff.mpr ⟨as', ax⟩, mem_sdiff.mpr ⟨bs, bx⟩⟩⟩)

-- If the edge bound 2 - 4/k holds up to size 4k^12, a smallest violation
-- of the next bound 2 - 2/k expands on sets with small closed neighbourhood.
private lemma expanding_set [Fintype V] {k : ℕ}
    (localBound : ∀ Y : Finset V, Y.card ≤ sizeLimit k →
      k * (G.induce (Y : Set V)).edgeSet.ncard + 4 * Y.card ≤ 2 * k * Y.card)
    (dense : 2 * k * Fintype.card V < k * G.edgeSet.ncard + 2 * Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ Grows G S k (k ^ 12) := by
  classical
  let E (Y : Finset V) := (G.induce (Y : Set V)).edgeSet.ncard
  let F := univ.powerset.filter fun S : Finset V => 2 * k * S.card < k * E S + 2 * S.card
  have start : univ ∈ F := by
    have all : E univ = G.edgeSet.ncard := by
      unfold E
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      change (G.induce (↑(univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card
      rw [← card_filter_edgeFinset_toFinset_subset]
      simp
    exact mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by simpa [all]⟩
  obtain ⟨S, hs, minimal⟩ := exists_min_image F Finset.card ⟨univ, start⟩
  have gt : 2 * k * S.card < k * E S + 2 * S.card := (mem_filter.mp hs).2
  have ne : S.Nonempty := by
    by_contra! empty
    have h := localBound S (by simp [empty])
    change k * E S + 4 * S.card ≤ _ at h
    omega
  refine ⟨S, ne, ?_⟩
  intro X Y hx xy ys small closed
  have xs := xy.trans ys
  have rest : k * E (S \ X) + 2 * (S \ X).card ≤ 2 * k * (S \ X).card := by
    by_contra! bad
    have ge := minimal (S \ X) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), bad⟩)
    rw [card_sdiff_of_subset xs] at ge
    have := card_pos.mpr hx
    have := card_le_card xs
    omega
  have count := Nat.mul_le_mul_left k (edge_split G X Y S xy closed)
  change k * E S ≤ k * (E (S \ X) + E Y) at count
  have loc : k * E Y + 4 * Y.card ≤ 2 * k * Y.card := localBound Y small
  have card : (S \ X).card + X.card = S.card := card_sdiff_add_card_eq_card xs
  have eqn := congrArg (fun a => 2 * k * a) card
  linarith only [count, gt, rest, loc, card, eqn, card_le_card xy]

private lemma edge_bound (i : ℕ) : ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    ¬ Meets G lengths → Fintype.card V ≤ cutoff i →
    scale i * G.edgeSet.ncard + 4 * Fintype.card V ≤ 2 * scale i * Fintype.card V := by
  induction i with
  | zero =>
    intro V _ G free size
    have forest : G.IsAcyclic := by
      intro v c hc
      have le := hc.length_le_natCard
      rw [Nat.card_eq_fintype_card] at le
      exact free ⟨v, c, hc, .inl (le.trans size)⟩
    have sum := forest.ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_eq_fintype_card (α := V)] at sum
    rw [show scale 0 = 200 by rfl]
    omega
  | succ i ih =>
    intro V _ G free size
    rw [scale_succ]
    by_contra! bad
    have dense : 2 * scale i * Fintype.card V <
        scale i * G.edgeSet.ncard + 2 * Fintype.card V := by linarith only [bad]
    obtain ⟨S, hs, grow⟩ := expanding_set (G := G) (k := scale i) (fun Y hy => by
      simpa using ih (G.induce (Y : Set V)) (avoids_induce free Y)
        (by simpa [cutoff] using hy)) dense
    obtain ⟨v, c, hc, len⟩ := meets_bands (scale_large i).1 hs grow
    have le := hc.length_le_natCard
    rw [Nat.card_eq_fintype_card] at le
    exact free ⟨v, c, hc, .inr ⟨i, Nat.zero_le _, len, le.trans size⟩⟩

end EdgeBounds

/--
Resolved true: Verstraëte proved non-constructively that such a set `A` of density `0` exists; Liu
and Montgomery later showed that the powers of `2` work (every graph of large enough average degree
has a cycle whose length is a power of `2`). erdosproblems.com/72 lists the problem as proved.
Source: T. F. Bloom, Erdős Problems, Problem #72, https://www.erdosproblems.com/72 (status PROVED);
resolution: J. Verstraëte, Unavoidable cycle lengths in graphs, J. Graph Theory 49 (2005), 151-167;
H. Liu and R. Montgomery, A solution to Erdős and Hajnal's odd cycle problem, arXiv:2010.15802
(2020), erdosproblems.com/72: solved by Verstraëte (a non-constructive proof that such a set A
exists); Liu and Montgomery (abstract of arXiv:2010.15802) proved that an average degree condition
forces a cycle whose length is a power of 2, https://www.erdosproblems.com/72.
-/
public theorem zeroDensityUnavoidableCycleLengths_holds : zeroDensityUnavoidableCycleLengths := by
  refine ⟨lengths, lengths_density, 4, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0] with n pos
  intro G dense
  by_contra free
  have size : Fintype.card (Fin n) ≤ cutoff n := by
    rw [Fintype.card_fin]
    exact (scale_large n).2.le.trans ((Nat.le_self_pow (by decide : 12 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
  have bound := edge_bound n G free size
  rw [Fintype.card_fin] at bound
  have large : 4 * n ≤ 2 * G.edgeSet.ncard := by exact_mod_cast dense
  have := Nat.mul_le_mul_left (scale n) large
  linarith only [this, bound, pos]

end MathlibExt.GraphTheory.ZeroDensityCycleLengthsErdosProblem72Wanted
