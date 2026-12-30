/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.SelectionPrinciplesShared
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Lindelof

/-!
# The Reznichenko property of the pointwise function space on Baire space

`baireSpaceCpReznichenko_holds` follows by grouping the functions that satisfy
finite pointwise approximation requirements.

A code lists sample points and specifies an error bound. Each function covers
the open set of codes for which it approximates the closure point. Call a set
of codes large if it admits no grouping that allows arbitrary finite exclusions.
If the whole space were large, we could shrink two large sets in turn, fixing
one coordinate at each step while preventing the next function in a countable
subcover from covering both limits. Openness then contradicts the cover of pairs.
-/

@[expose] public section

namespace MathlibExt.Topology.BaireSpaceCpReznichenkoAMR134Problem0043Wanted

open MathlibExt.Topology.SelectionPrinciplesShared
open Set Filter _root_.Topology

/-- Tsaban, Milestone Problem 16.2 (Sakai, Question 3.6): `C_p(ℕ^ℕ)` has the Reznichenko property,
where `ℕ^ℕ` is the Baire space `ℕ → ℕ` (product topology, `ℕ` discrete). -/
def baireSpaceCpReznichenko : Prop :=
  HasReznichenkoProperty (Cp (ℕ → ℕ))

section Helpers

private abbrev Codes := ℕ → ℕ → ℕ

variable {Y : Type}
variable (U : Y → Set (ℕ → ℕ → ℕ))

/-- At stage `n` we may exclude any finite set of indices. Each point must be
covered eventually, uniformly over these exclusions. -/
private def GroupableOn (U : Y → Set Codes) (s : Set Codes) : Prop :=
  ∃ F : ℕ → Finset Y → Finset Y, (∀ n d, Disjoint (F n d) d) ∧
    ∀ x ∈ s, ∀ᶠ n : ℕ in atTop, ∀ d, ∃ i ∈ F n d, x ∈ U i

private lemma groupable_union (s : ℕ → Set Codes) (h : ∀ n, GroupableOn U (s n)) :
    GroupableOn U (⋃ n, s n) := by
  classical
  unfold GroupableOn at h
  choose F hd hc using h
  refine ⟨fun n d => (Finset.range (n + 1)).biUnion (fun k => F k n d), ?_, ?_⟩
  · intro n d
    exact Finset.disjoint_left.mpr fun i hi hi' => by
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hi
      exact Finset.disjoint_left.mp (hd k n d) hk hi'
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    filter_upwards [hc k x hk, eventually_ge_atTop k] with n hn hkn
    intro d
    obtain ⟨i, hi, hxi⟩ := hn d
    exact ⟨i, Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hi⟩, hxi⟩

private lemma blocks (F : ℕ → Finset Y → Finset Y) (hd : ∀ n d, Disjoint (F n d) d) :
    ∃ D : ℕ → Finset Y, Pairwise fun m n => Disjoint (F m (D m)) (F n (D n)) := by
  classical
  let D : ℕ → Finset Y := Nat.rec ∅ fun n d => d ∪ F n d
  have hm : Monotone D := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  have aux : ∀ m n, m < n → Disjoint (F m (D m)) (F n (D n)) := by
    intro m n h
    have hs : F m (D m) ⊆ D (m + 1) := Finset.subset_union_right
    exact (hd n (D n)).symm.mono_left (hs.trans (hm h))
  exact ⟨D, fun {m n} h => (lt_or_gt_of_ne h).elim (aux m n) fun l => (aux n m l).symm⟩

/-- On a large set, missing any finite block beyond a fixed cutoff leaves a large set. -/
private lemma cutoff (s : Set Codes) (hs : ¬ GroupableOn U s) :
    ∃ d : Finset Y, ∀ b : Finset Y, Disjoint b d →
      ¬ GroupableOn U {x ∈ s | ∀ i ∈ b, x ∉ U i} := by
  classical
  by_contra! h
  choose B hd hb using h
  obtain ⟨D, hp⟩ := blocks (fun _ => B) (fun _ => hd)
  obtain ⟨F, hf, hc⟩ := groupable_union U _ (fun n => hb (D n))
  -- A finite exclusion can meet only finitely many of the disjoint blocks.
  have fresh (d : Finset Y) : ∀ᶠ n : ℕ in atTop, ∀ i ∈ d, i ∉ B (D n) := by
    rw [eventually_all_finset]
    intro i _
    by_cases hi : ∃ k, i ∈ B (D k)
    · obtain ⟨k, hk⟩ := hi
      filter_upwards [eventually_gt_atTop k] with n hn
      exact Finset.disjoint_left.mp (hp hn.ne) hk
    exact Eventually.of_forall fun n hn => hi ⟨n, hn⟩
  choose K hK using fun d => (fresh d).exists
  apply hs
  refine ⟨fun n d => F n d ∪ (B (D (K d)) \ d), ?_, ?_⟩
  · intro n d
    exact Finset.disjoint_union_left.mpr ⟨hf n d, Finset.sdiff_disjoint⟩
  intro x hx
  by_cases hmiss : ∃ n, ∀ i ∈ B (D n), x ∉ U i
  · obtain ⟨n, hn⟩ := hmiss
    filter_upwards [hc x (mem_iUnion.mpr ⟨n, hx, hn⟩)] with k hk
    intro d
    obtain ⟨i, hi, hu⟩ := hk d
    exact ⟨i, Finset.mem_union_left _ hi, hu⟩
  push Not at hmiss
  exact Eventually.of_forall fun n d => by
    obtain ⟨i, hi, hu⟩ := hmiss (K d)
    exact ⟨i, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, fun e => hK d i e hi⟩), hu⟩

private abbrev LargeSet (U : Y → Set Codes) := {s : Set Codes // ¬ GroupableOn U s}

private lemma shrink (s : LargeSet U) (n : ℕ) :
    ∃ t : LargeSet U, t.val ⊆ s.val ∧
      ∀ x ∈ t.val, ∀ y ∈ t.val, x n.unpair.1 n.unpair.2 = y n.unpair.1 n.unpair.2 := by
  let v (x : Codes) := x n.unpair.1 n.unpair.2
  let T (k : ℕ) := {x ∈ s.val | v x = k}
  have h : ∃ k, ¬ GroupableOn U (T k) := by
    by_contra! h
    apply s.property
    have e : s.val = ⋃ k, T k :=
      Set.ext fun x => by simp [T]
    rw [e]
    exact groupable_union U T h
  obtain ⟨k, hk⟩ := h
  exact ⟨⟨T k, hk⟩, fun _ hx => hx.1, fun _ hx _ hy => hx.2.trans hy.2.symm⟩

private lemma limit_codes (s : ℕ → LargeSet U)
    (hs : ∀ n, (s (n + 1)).val ⊆ (s n).val)
    (he : ∀ n, ∀ x ∈ (s (n + 1)).val, ∀ y ∈ (s (n + 1)).val,
      x n.unpair.1 n.unpair.2 = y n.unpair.1 n.unpair.2) :
    ∃ x : Codes, ∃ p : ℕ → Codes, (∀ n, p n ∈ (s n).val) ∧ Tendsto p atTop (𝓝 x) := by
  have h (n : ℕ) : (s n).val.Nonempty := by
    by_contra hn
    exact (s n).property ⟨fun _ _ => ∅, by simp, fun x hx => (hn ⟨x, hx⟩).elim⟩
  choose p hp using fun n => show ∃ x, x ∈ (s n).val from h n
  refine ⟨fun i j => p (Nat.pair i j + 1) i j, p, hp, tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => ?_⟩
  have ha : Antitone fun n => (s n).val := antitone_nat_of_succ_le hs
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Nat.pair i j + 1)] with n hn
  simpa using he (Nat.pair i j) _ (hp _) _ (ha hn (hp n))

private def Refines (n : ℕ) (s t : Set Codes) : Prop :=
  t ⊆ s ∧ ∀ x ∈ t, ∀ y ∈ t, x n.unpair.1 n.unpair.2 = y n.unpair.1 n.unpair.2

/-- Alternately refine two large sets. Each side deals with the new exceptions
introduced by the other side, as well as the next member of the subcover. -/
private lemma grouping (ho : ∀ i, IsOpen (U i))
    (hc : ∀ d : Finset Y, ∀ x y : Codes, ∃ i ∉ d, x ∈ U i ∧ y ∈ U i) :
    GroupableOn U univ := by
  classical
  by_contra h
  let a : LargeSet U := ⟨univ, h⟩
  choose D hd using fun s : LargeSet U => cutoff U s.val s.property
  have refineSide (s : LargeSet U) (b : Finset Y) (n : ℕ) :
      ∃ t : LargeSet U, Refines n s.val t.val ∧
        ∀ i ∈ b, i ∉ D s → ∀ x ∈ t.val, x ∉ U i := by
    obtain ⟨t, ht, he⟩ := shrink U ⟨_, hd s (b \ D s) Finset.sdiff_disjoint⟩ n
    exact ⟨t, ⟨fun _ hx => (ht hx).1, he⟩, fun i hi hi' _ hx =>
      (ht hx).2 i (Finset.mem_sdiff.mpr ⟨hi, hi'⟩)⟩
  let I := {i : Y // i ∉ D a}
  have : Nonempty I := by
    obtain ⟨i, hi, _⟩ := hc (D a) 0 0
    exact ⟨i, hi⟩
  obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover
    (fun i : I => U i.val ×ˢ U i.val) (fun i => (ho _).prod (ho _)) (by
      intro p _
      obtain ⟨i, hi, hu⟩ := hc (D a) p.1 p.2
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hu⟩)
  let Avoid (s t : LargeSet U) (i : Y) :=
    ∀ x ∈ s.val, ∀ y ∈ t.val, x ∈ U i → y ∉ U i
  let State := {p : LargeSet U × LargeSet U //
    ∀ i ∈ D p.1, i ∉ D a → Avoid p.1 p.2 i}
  have step (n : ℕ) (p : State) :
      ∃ q : State, Refines n p.val.1.val q.val.1.val ∧ Refines n p.val.2.val q.val.2.val ∧
        Avoid q.val.1 q.val.2 (f n).val := by
    obtain ⟨s, hs, hleft⟩ := refineSide p.val.1 (insert (f n).val (D p.val.2)) n
    obtain ⟨t, ht, hright⟩ := refineSide p.val.2 (D s) n
    have left (i : Y) (hi : i ∈ insert (f n).val (D p.val.2)) (ha : i ∉ D a) :
        Avoid s t i := by
      intro x hx y hy hu
      by_cases e : i ∈ D p.val.1
      · exact p.property i e ha x (hs.1 hx) y (ht.1 hy) hu
      exact (hleft i hi e x hx hu).elim
    refine ⟨⟨(s, t), ?_⟩, hs, ht, left _ (Finset.mem_insert_self ..) (f n).property⟩
    intro i hi ha
    by_cases e : i ∈ D p.val.2
    · exact left i (Finset.mem_insert_of_mem e) ha
    exact fun _ _ y hy _ => hright i hi e y hy
  choose next hn using step
  let p : ℕ → State := Nat.rec ⟨(a, a), fun _ hi ha => (ha hi).elim⟩ next
  obtain ⟨x, u, hu, hx⟩ := limit_codes U (fun n => (p n).val.1)
    (fun n => (hn n (p n)).1.1) (fun n => (hn n (p n)).1.2)
  obtain ⟨y, v, hv, hy⟩ := limit_codes U (fun n => (p n).val.2)
    (fun n => (hn n (p n)).2.1.1) (fun n => (hn n (p n)).2.1.2)
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hf (mem_univ (x, y)))
  have hm : Antitone fun n => (p n).val.1.val :=
    antitone_nat_of_succ_le fun n => (hn n (p n)).1.1
  have hm' : Antitone fun n => (p n).val.2.val :=
    antitone_nat_of_succ_le fun n => (hn n (p n)).2.1.1
  obtain ⟨n, hnk, hu', hv'⟩ := ((eventually_ge_atTop (k + 1)).and
    ((hx.eventually ((ho (f k).val).eventually_mem hk.1)).and
      (hy.eventually ((ho (f k).val).eventually_mem hk.2)))).exists
  exact (hn k (p k)).2.2 _ (hm hnk (hu n)) _ (hm' hnk (hv n)) hu' hv'

private abbrev Functions := Cp (ℕ → ℕ)

/-- The first entry specifies both the tuple length and the requested precision. -/
private def CloseOn (y g : Functions) (x : Codes) : Prop :=
  ∀ i ∈ Finset.range (x 0 0),
    dist (g.val (x (i + 1))) (y.val (x (i + 1))) < 1 / ((x 0 0 : ℝ) + 1)

private lemma open_codes (y g : Functions) : IsOpen {x | CloseOn y g x} := by
  refine isOpen_iff_eventually.mpr fun x hx => ?_
  have hn : ∀ᶠ z : Codes in 𝓝 x, z 0 0 = x 0 0 := by
    have he : Continuous (fun z : Codes => z 0 0) :=
      (continuous_apply 0).comp (continuous_apply 0)
    exact he.continuousAt (isOpen_discrete {x 0 0} |>.mem_nhds rfl)
  have hi : ∀ᶠ z : Codes in 𝓝 x, ∀ i ∈ Finset.range (x 0 0),
      dist (g.val (z (i + 1))) (y.val (z (i + 1))) < 1 / ((x 0 0 : ℝ) + 1) := by
    rw [eventually_all_finset]
    intro i h
    exact (isOpen_lt ((g.property.comp (continuous_apply (i + 1))).dist
      (y.property.comp (continuous_apply (i + 1)))) continuous_const).eventually_mem (hx i h)
  filter_upwards [hn, hi] with z hz h
  unfold CloseOn
  rwa [hz]

private lemma close_nhds (y : Functions) (x : Codes) : {g | CloseOn y g x} ∈ 𝓝 y := by
  change ∀ᶠ g in 𝓝 y, CloseOn y g x
  unfold CloseOn
  rw [eventually_all_finset]
  intro i _
  have h : Continuous fun g : Functions => g.val (x (i + 1)) :=
    (continuous_apply _).comp continuous_subtype_val
  exact h.continuousAt (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat)

private lemma code_basis (y : Functions) (V : Set Functions) (hV : V ∈ 𝓝 y) :
    ∃ x : Codes, ∀ g, CloseOn y g x → g ∈ V := by
  rw [nhds_subtype_eq_comap, mem_comap] at hV
  obtain ⟨W, hw, hsub⟩ := hV
  rw [nhds_pi, Filter.mem_pi] at hw
  obtain ⟨S, hs, T, ht, hT⟩ := hw
  let P := insert (0 : ℕ → ℕ) S
  have : Countable P := (hs.insert _).countable.to_subtype
  have : Nonempty P := ⟨⟨0, mem_insert _ _⟩⟩
  obtain ⟨p, hp⟩ := exists_surjective_nat P
  let x (n : ℕ) : Codes := fun k => Nat.casesOn k (fun _ => n) (fun i => (p i).val)
  suffices ∀ᶠ n in atTop, ∀ a ∈ S, ∀ g, CloseOn y g (x n) → g.val a ∈ T a by
    obtain ⟨n, hn⟩ := this.exists
    exact ⟨x n, fun g hg => hsub (hT fun a ha => hn a ha g hg)⟩
  rw [eventually_all_finite hs]
  intro a ha
  obtain ⟨i, hi⟩ := hp ⟨a, mem_insert_of_mem _ ha⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ht a)
  have he : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1) < r :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)
  filter_upwards [he, eventually_gt_atTop i] with n hn hin
  intro g hg
  have h : dist (g.val (p i).val) (y.val (p i).val) < 1 / ((n : ℝ) + 1) :=
    hg i (Finset.mem_range.mpr hin)
  rw [hi] at h
  exact hball (h.trans hn)

end Helpers

/--
Resolved true: `C_p(ℕ^ℕ)` has the Reznichenko property. The problem list's Notes added in proof
record Sakai's theorem that every analytic set of reals, in particular `ℕ^ℕ`, satisfies `(B_Ω
B_Ω^gp)`, and that this answers the problem in the affirmative. Source: B. Tsaban, Selection
principles in mathematics: A milestone of open problems, Note di Matematica 22 (2003/2004),
arXiv:math/0312182, Problem 16.2 (M. Sakai, Question 3.6); resolution: M. Sakai, Weak
Fréchet-Urysohn property in function spaces, as recorded in the problem list's Notes added in proof
(arXiv:math/0312182), Notes added in proof: Sakai proved that every analytic set of reals, in
particular the Baire space ℕ^ℕ, satisfies (B_Ω B_Ω^gp), and 'This also answers Problem 16.2 in the
affirmative' (Section 16 of the list: if X satisfies (Ω Ω^gp) then C_p(X) has the Reznichenko
property, by Sakai's characterization), https://arxiv.org/abs/math/0312182.
-/
public theorem baireSpaceCpReznichenko_holds : baireSpaceCpReznichenko
    := by
  intro A y hy
  let U (i : A) := {x | CloseOn y i.val x}
  have hc (d : Finset A) (x z : Codes) : ∃ i ∉ d, x ∈ U i ∧ z ∈ U i := by
    let B := Subtype.val '' (d : Set A)
    have hb : Bᶜ ∈ 𝓝 y := by
      apply (d.finite_toSet.image Subtype.val).isClosed.isOpen_compl.mem_nhds
      rintro ⟨i, _, rfl⟩
      exact hy.2 i.property
    obtain ⟨g, hg, hgA⟩ := mem_closure_iff_nhds.mp hy.1 _
      (inter_mem hb (inter_mem (close_nhds y x) (close_nhds y z)))
    exact ⟨⟨g, hgA⟩, fun hi => hg.1 ⟨⟨g, hgA⟩, hi, rfl⟩, hg.2⟩
  obtain ⟨F, hd, hf⟩ := grouping U (fun i => open_codes y i.val) hc
  obtain ⟨D, hp⟩ := blocks F hd
  let e : A ↪ Functions := Function.Embedding.subtype _
  refine ⟨fun n => (F n (D n)).map e, ?_, fun _ _ h => (Finset.disjoint_map e).mpr (hp h), ?_⟩
  · intro n g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hg
    exact i.property
  intro V hV
  obtain ⟨x, hx⟩ := code_basis y V hV
  filter_upwards [hf x (mem_univ x)] with n hn
  obtain ⟨i, hi, hu⟩ := hn (D n)
  exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, hx _ hu⟩

end MathlibExt.Topology.BaireSpaceCpReznichenkoAMR134Problem0043Wanted
