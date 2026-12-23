/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.SetTheory.Cardinal.Aleph
public import MathlibExt.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Algebra.Order.SuccPred
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.PartialSups
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Small finite subgraphs of large chromatic number (Erdős Problem 110)

Erdős Problem 110 (Erdős, Hajnal and Szemerédi): is there some `F(n)` such that every graph with
chromatic number `ℵ₁` has, for all large `n`, a subgraph with chromatic number `n` on at most `F(n)`
vertices? `smallFiniteSubgraphsOfEveryChromaticNumber_refuted` shows that there is not.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.FiniteSubgraphChromaticGrowthErdosProblem110Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #110, https://www.erdosproblems.com/110 (status
DISPROVED). UnsolvedMath record UM-30006726 (`EP-110`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Chromatic number `ℵ₁` is `MathlibExt`'s `SimpleGraph.chromaticCardinal G = ℵ₁` (the least
cardinality of a color type of a proper coloring); the finite subgraphs use Mathlib's
`chromaticNumber`. Subgraphs are taken induced (see the target); vertex types are in `Type`.
-/

/-- Erdős Problem 110 (Erdős, Hajnal and Szemerédi): there is `F : ℕ → ℕ` such that every graph with
chromatic number `ℵ₁` has, for all large `n`, a subgraph with chromatic number `n` on at most `F(n)`
vertices (taken induced; any subgraph with chromatic number `n` on a vertex set `W` gives an induced
one on a subset of `W`). -/
def smallFiniteSubgraphsOfEveryChromaticNumber : Prop :=
  ∃ F : ℕ → ℕ, ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = Cardinal.aleph 1 →
    ∀ᶠ n : ℕ in Filter.atTop, ∃ W : Finset V, W.card ≤ F n ∧
      (G.induce (W : Set V)).chromaticNumber = n

open Cardinal

section

variable {Ω : Type*} [LinearOrder Ω]

/-! ### Interlacing sequences -/

section Interlaces

variable {m n q r : ℕ} {a b : ℕ → Ω} {θ : Ω}

/-- The first `n` terms of `b` interlace with the terms of `a` after its first one:
`a 1 < b 0 < a 2 < b 1 < ... < a n < b (n - 1) < a (n + 1)`. -/
private def Interlaces (n : ℕ) (a b : ℕ → Ω) : Prop :=
  ∀ i < n, a (i + 1) < b i ∧ b i < a (i + 2)

private lemma Interlaces.mono (hmn : m ≤ n) (h : Interlaces n a b) : Interlaces m a b :=
  fun i hi ↦ h i (hi.trans_le hmn)

private lemma Interlaces.apply_one_lt (h : Interlaces n a b) (hn : 2 ≤ n) : a 1 < b 1 :=
  ((h 0 (by omega)).1.trans (h 0 (by omega)).2).trans (h 1 (by omega)).1

private lemma Interlaces.strictMonoOn (h : Interlaces n a b) : StrictMonoOn b (Set.Iio n) :=
  strictMonoOn_of_lt_add_one Set.ordConnected_Iio
    fun i _ hi hi' ↦ (h i hi).2.trans (h (i + 1) hi').1

/-- `θ` lies between the consecutive terms `a q` and `a (q + 1)`. -/
private def InGap (θ : Ω) (a : ℕ → Ω) (q : ℕ) : Prop := a q ≤ θ ∧ θ < a (q + 1)

private lemma Interlaces.inGap_unique (h : Interlaces n a b) (hq : q < n) (hr : r < n)
    (hbq : InGap θ b q) (hbr : InGap θ b r) : q = r := by
  have hle : ∀ {i j}, i < j → j < n → b (i + 1) ≤ b j := fun {_ j} hij hj ↦
    h.strictMonoOn.monotoneOn (Nat.lt_of_le_of_lt hij hj) hj hij
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (not_lt.1 fun hlt ↦ ?_)
  exacts [(hbr.2.trans_le (hle hlt hq)).not_ge hbq.1, (hbq.2.trans_le (hle hlt hr)).not_ge hbr.1]

private lemma Interlaces.inGap_right (h : Interlaces n a b) (hq : q + 2 < n)
    (ha : InGap θ a (q + 2)) : InGap θ b q ∨ InGap θ b (q + 1) := by
  rcases le_or_gt (b (q + 1)) θ with hθ | hθ
  · exact .inr ⟨hθ, ha.2.trans (h (q + 2) hq).1⟩
  · exact .inl ⟨((h q (by omega)).2.trans_le ha.1).le, hθ⟩

private lemma Interlaces.inGap_left (h : Interlaces n a b) (hq : q + 1 < n) (hb : InGap θ b q) :
    InGap θ a (q + 1) ∨ InGap θ a (q + 2) := by
  rcases le_or_gt (a (q + 2)) θ with hθ | hθ
  · exact .inr ⟨hθ, hb.2.trans (h (q + 1) hq).2⟩
  · exact .inl ⟨((h q (by omega)).1.trans_le hb.1).le, hθ⟩

end Interlaces

/-! ### Coloring few sequences -/

section Finite

variable {W : Type*} {H : SimpleGraph W} {n : ℕ} {g : W → ℕ → Ω} {θ : Ω}

/-- Along a walk whose consecutive sequences interlace, the gap containing `θ` moves by at most two
places at each step. -/
private lemma exists_inGap_of_walk
    (hH : ∀ a b, H.Adj a b → Interlaces n (g a) (g b) ∨ Interlaces n (g b) (g a)) {a b : W}
    (p : H.Walk a b) : ∀ q, 2 * p.length ≤ q → q + 2 * p.length < n → InGap θ (g a) q →
      ∃ r, q ≤ r + 2 * p.length ∧ r ≤ q + 2 * p.length ∧ InGap θ (g b) r := by
  induction p with
  | nil => exact fun q _ _ ha ↦ ⟨q, le_rfl, le_rfl, ha⟩
  | @cons a c b hac p ih =>
    intro q hq hqn ha
    rw [SimpleGraph.Walk.length_cons] at hq hqn ⊢
    obtain ⟨r, h₁, h₂, hc⟩ : ∃ r, q ≤ r + 2 ∧ r ≤ q + 2 ∧ InGap θ (g c) r := by
      rcases hH a c hac with h | h
      · obtain ⟨q, rfl⟩ : ∃ q₀, q = q₀ + 2 := ⟨q - 2, by omega⟩
        rcases h.inGap_right (by omega) ha with h | h <;> exact ⟨_, by omega, by omega, h⟩
      · rcases h.inGap_left (by omega) ha with h | h <;> exact ⟨_, by omega, by omega, h⟩
    obtain ⟨s, h₃, h₄, hb⟩ := ih r (by omega) (by omega) hc
    exact ⟨s, by omega, by omega, hb⟩

/-- If `4 |W| + 4 ≤ n`, the elements of `W` can be given three colors so that `a` and `b` differ in
color whenever the first `n` terms of `g b` interlace with the terms of `g a`. -/
private lemma exists_three_coloring [Finite W] (g : W → ℕ → Ω) (hn : 4 * Nat.card W + 4 ≤ n) :
    ∃ p : W → Fin 3, ∀ a b, Interlaces n (g a) (g b) → p a ≠ p b := by
  let H : SimpleGraph W := SimpleGraph.fromRel fun a b ↦ Interlaces n (g a) (g b)
  have hH : ∀ a b, H.Adj a b → Interlaces n (g a) (g b) ∨ Interlaces n (g b) (g a) :=
    fun a b h ↦ h.2
  let o : W → W := fun a ↦ (H.connectedComponentMk a).out
  let θ : W → Ω := fun a ↦ g (o a) (2 * Nat.card W)
  have hgap : ∀ a, (∃ c, H.Adj a c) → ∃ q, 2 ≤ q ∧ q + 2 < n ∧ InGap (θ a) (g a) q := by
    rintro a ⟨c, hac⟩
    obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact
      (Quot.out_eq (H.connectedComponentMk a))).exists_isPath
    have hlen := hp.length_lt_natCard
    have hstart : InGap (θ a) (g (o a)) (2 * Nat.card W) := by
      refine ⟨le_rfl, ?_⟩
      obtain ⟨d, hd⟩ : ∃ d, H.Adj (o a) d := by
        by_cases hnil : p.Nil
        exacts [⟨c, by rwa [show o a = a from hnil.eq]⟩, ⟨_, p.adj_snd hnil⟩]
      obtain ⟨k, hk⟩ : ∃ k, 2 * Nat.card W = k + 1 := ⟨2 * Nat.card W - 1, by omega⟩
      simp only [θ, hk]
      rcases hH _ _ hd with h | h
      · exact (h k (by omega)).1.trans (h k (by omega)).2
      · exact (h (k + 1) (by omega)).2.trans (h (k + 2) (by omega)).1
    obtain ⟨q, h₁, h₂, hq⟩ := exists_inGap_of_walk hH p _ (by omega) (by omega) hstart
    exact ⟨q, by omega, by omega, hq⟩
  choose! f hf using hgap
  refine ⟨fun a ↦ ⟨f a % 3, Nat.mod_lt _ (by omega)⟩, fun a b hab ↦ ?_⟩
  have hadj : H.Adj a b := by
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, .inl hab⟩
    rintro rfl
    exact (hab.apply_one_lt (by omega)).false
  obtain ⟨ha₂, han, ha⟩ := hf a ⟨b, hadj⟩
  obtain ⟨-, hbn, hb⟩ := hf b ⟨a, hadj.symm⟩
  have hθ : θ a = θ b := by
    simp only [θ, o, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj]
  obtain ⟨q, hq⟩ : ∃ q, f a = q + 2 := ⟨f a - 2, by omega⟩
  rw [hq, hθ] at ha
  rw [Ne, Fin.mk.injEq]
  rcases hab.inGap_right (by omega) ha with h | h
  all_goals
    have := hab.inGap_unique (by omega) (by omega) h hb
    omega

end Finite

/-! ### Large sets of sequences -/

section Large

/-- The members of `S` that start with `α`, with this first term removed. -/
private def tails (α : Ω) (S : Set (ℕ → Ω)) : Set (ℕ → Ω) :=
  (fun a i ↦ a (i + 1)) '' {a ∈ S | a 0 = α}

/-- For unboundedly many `α₀`, for unboundedly many `α₁`, ..., for unboundedly many `αₙ₋₁`, some
member of `S` starts with `α₀, ..., αₙ₋₁`. -/
private def Large : ℕ → Set (ℕ → Ω) → Prop
  | 0, S => S.Nonempty
  | n + 1, S => ∀ β, ∃ α, β < α ∧ Large n (tails α S)

private lemma exists_alternating_of_large (n : ℕ) (α : Ω) (S T : Set (ℕ → Ω)) (hS : Large n S)
    (hT : Large (n + 2) T) : ∃ a ∈ S, ∃ b ∈ T, (0 < n → α < b 0) ∧ (∀ i < n, b i < a i) ∧
      ∀ i, i + 1 < n → a i < b (i + 1) := by
  induction n generalizing α S T with
  | zero =>
    obtain ⟨a, ha⟩ := hS
    obtain ⟨β, -, h⟩ := hT α
    obtain ⟨γ, -, _, _, ⟨⟨b, ⟨hb, -⟩, -⟩, -⟩, -⟩ := h α
    exact ⟨a, ha, b, hb, by simp⟩
  | succ n ih =>
    obtain ⟨β, hαβ, hT'⟩ := hT α
    obtain ⟨γ, hβγ, hS'⟩ := hS β
    obtain ⟨_, ⟨a, ⟨ha, rfl⟩, rfl⟩, _, ⟨b, ⟨hb, rfl⟩, rfl⟩, h₀, h₁, h₂⟩ := ih γ _ _ hS' hT'
    refine ⟨a, ha, b, hb, fun _ ↦ hαβ, ?_, ?_⟩ <;> rintro (_ | i) hi
    exacts [hβγ, h₁ i (by omega), h₀ (by omega), h₂ i (by omega)]

/-- Two large sets of sequences contain interlacing sequences, one in each. -/
private lemma exists_interlaces_of_large [Nonempty Ω] {n : ℕ} {S T : Set (ℕ → Ω)}
    (hS : Large (n + 2) S) (hT : Large (n + 2) T) : ∃ a ∈ S, ∃ b ∈ T, Interlaces n a b := by
  obtain ⟨θ⟩ := ‹Nonempty Ω›
  obtain ⟨α, -, h⟩ := hS θ
  obtain ⟨β, -, h⟩ := h θ
  obtain ⟨_, ⟨_, ⟨⟨a, ⟨ha, -⟩, rfl⟩, rfl⟩, rfl⟩, b, hb, h₀, h₁, h₂⟩ :=
    exists_alternating_of_large n β _ T h hT
  refine ⟨a, ha, b, hb, ?_⟩
  rintro (_ | i) hi
  exacts [⟨h₀ hi, h₁ 0 hi⟩, ⟨h₂ i hi, h₁ (i + 1) hi⟩]

private lemma exists_forall_lt (hΩ : ℵ₀ < Order.cof Ω) {ι : Type*} [Countable ι] (f : ι → Ω) :
    ∃ α, ∀ i, f i < α := by
  have hf : ¬ IsCofinal (Set.range f) := fun h ↦
    ((Order.cof_le h).trans (Set.countable_range f).le_aleph0).not_gt hΩ
  simpa using not_isCofinal_iff.1 hf

/-- Some sequence belongs to none of countably many sets that are not large. -/
private lemma exists_forall_notMem (hΩ : ℵ₀ < Order.cof Ω) (N : ℕ → ℕ) (S : ℕ → Set (ℕ → Ω))
    (hS : ∀ k, ¬ Large (N k) (S k)) : ∃ a : ℕ → Ω, ∀ k, a ∉ S k := by
  have hstep : ∀ F : ℕ → Set (ℕ → Ω), ∃ α, ∀ k n, ¬ Large (n + 1) (F k) →
      ¬ Large n (tails α (F k)) := by
    intro F
    have h : ∀ i : {i : ℕ × ℕ // ¬ Large (i.2 + 1) (F i.1)}, ∃ β, ∀ α, β < α →
        ¬ Large i.1.2 (tails α (F i.1.1)) := by
      rintro ⟨i, hi⟩
      obtain ⟨β, hβ⟩ := not_forall.1 hi
      exact ⟨β, fun α hα h ↦ hβ ⟨α, hα, h⟩⟩
    choose β hβ using h
    obtain ⟨α, hα⟩ := exists_forall_lt hΩ β
    exact ⟨α, fun k n h ↦ hβ ⟨(k, n), h⟩ α (hα _)⟩
  choose next hnext using hstep
  let F : ℕ → ℕ → Set (ℕ → Ω) := fun i ↦ Nat.rec S (fun _ F k ↦ tails (next F) (F k)) i
  let x : ℕ → Ω := fun i ↦ next (F i)
  have hF : ∀ i k n, ¬ Large (n + i) (S k) → ¬ Large n (F i k) := by
    intro i k
    induction i with
    | zero => exact fun n h ↦ h
    | succ i ih => exact fun n h ↦ hnext (F i) k n (ih (n + 1) (by rwa [Nat.add_right_comm]))
  have hx : ∀ i k, x ∈ S k → (fun j ↦ x (j + i)) ∈ F i k := by
    intro i k hk
    induction i with
    | zero => exact hk
    | succ i ih =>
      exact ⟨_, ⟨ih, congrArg x (Nat.zero_add i)⟩,
        funext fun j ↦ congrArg x (Nat.add_right_comm j 1 i)⟩
  exact ⟨x, fun k hk ↦ hF (N k) k 0 (by simpa using hS k) ⟨_, hx (N k) k hk⟩⟩

end Large

/-! ### The graph -/

section Graph

variable {N : ℕ → ℕ}

/-- A binary sequence can be chosen term by term, each term subject to a condition that depends on
the earlier ones. -/
private lemma exists_forall_apply (Q : ∀ i, (∀ j < i, Bool) → Bool → Prop)
    (hQ : ∀ i u, ∃ b, Q i u b) : ∃ r : ℕ → Bool, ∀ i, Q i (fun j _ ↦ r j) (r i) := by
  choose f hf using hQ
  refine ⟨fun i ↦ Nat.strongRecOn i f, fun i ↦ ?_⟩
  have h := hf i fun j _ ↦ Nat.strongRecOn j f
  rwa [← Nat.strongRecOn_eq f i] at h

/-- The graph on pairs of a sequence in `Ω` and a binary sequence in which two pairs are adjacent if
their binary sequences first differ at some place `k` and the first `N k` terms of one of their
sequences in `Ω` interlace with the other. -/
private def interlacingGraph (Ω : Type*) [LinearOrder Ω] (N : ℕ → ℕ) :
    SimpleGraph ((ℕ → Ω) × (ℕ → Bool)) where
  Adj v w := ∃ k, (∀ j < k, v.2 j = w.2 j) ∧ v.2 k ≠ w.2 k ∧
    (Interlaces (N k) v.1 w.1 ∨ Interlaces (N k) w.1 v.1)
  symm := ⟨fun _ _ ⟨k, h, hk, hs⟩ ↦ ⟨k, fun j hj ↦ (h j hj).symm, hk.symm, hs.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hk, _⟩ ↦ hk rfl⟩

private lemma isEmpty_coloring_nat (hΩ : ℵ₀ < Order.cof Ω) :
    IsEmpty ((interlacingGraph Ω N).Coloring ℕ) := by
  refine ⟨fun c ↦ ?_⟩
  have : Nonempty Ω := ⟨(exists_forall_lt hΩ Empty.elim).choose⟩
  obtain ⟨r, hr⟩ := exists_forall_apply
    (fun i u b ↦ ¬ Large (N i + 2)
      {a : ℕ → Ω | ∃ s : ℕ → Bool, (∀ j hj, s j = u j hj) ∧ s i = b ∧ c (a, s) = i})
    fun i u ↦ by
      by_contra! h
      obtain ⟨a, ⟨s, hs, hsi, ha⟩, b, ⟨t, ht, hti, hb⟩, hab⟩ :=
        exists_interlaces_of_large (h false) (h true)
      exact c.valid (v := (a, s)) (w := (b, t)) ⟨i, fun j hj ↦ (hs j hj).trans (ht j hj).symm,
        by simp [hsi, hti], .inl hab⟩ (ha.trans hb.symm)
  obtain ⟨a, ha⟩ := exists_forall_notMem hΩ _ _ hr
  exact ha (c (a, r)) ⟨r, fun _ _ ↦ rfl, rfl, rfl⟩

private lemma chromaticCardinal_interlacingGraph {Ω : Type} [LinearOrder Ω]
    (hΩ : ℵ₀ < Order.cof Ω) (hcard : #Ω = ℵ₁) (hN : ∀ k, 2 ≤ N k) :
    (interlacingGraph Ω N).chromaticCardinal = ℵ₁ := by
  have hmem : ℵ₁ ∈ {κ : Cardinal | ∃ (C : Type) (_ : #C = κ),
      Nonempty ((interlacingGraph Ω N).Coloring C)} := by
    refine ⟨Ω, hcard, ⟨SimpleGraph.Coloring.mk (fun v ↦ v.1 1) fun {v w} h ↦ ?_⟩⟩
    obtain ⟨k, -, -, h | h⟩ := h
    · exact (h.apply_one_lt (hN k)).ne
    · exact (h.apply_one_lt (hN k)).ne'
  refine (csInf_le' hmem).antisymm (le_csInf ⟨_, hmem⟩ ?_)
  rintro κ ⟨C, rfl, ⟨c⟩⟩
  by_contra! hC
  have : Countable C := mk_le_aleph0_iff.1 (lt_aleph_one_iff.1 hC)
  obtain ⟨f, hf⟩ := exists_injective_nat C
  exact (isEmpty_coloring_nat (N := N) hΩ).false
    (SimpleGraph.Coloring.mk (fun v ↦ f (c v)) fun h ↦ hf.ne (c.valid h))

private lemma colorable_induce_interlacingGraph (hN : Monotone N) (K : ℕ)
    (W : Finset ((ℕ → Ω) × (ℕ → Bool))) (hW : 4 * W.card + 4 ≤ N K) :
    ((interlacingGraph Ω N).induce (W : Set _)).Colorable (2 ^ K * 3) := by
  obtain ⟨p, hp⟩ := exists_three_coloring (n := N K)
    (fun w : (W : Set ((ℕ → Ω) × (ℕ → Bool))) ↦ w.1.1) (by simpa)
  let c : ((interlacingGraph Ω N).induce (W : Set _)).Coloring ((Fin K → Bool) × Fin 3) :=
    SimpleGraph.Coloring.mk (fun w ↦ (fun j ↦ w.1.2 j, p w)) fun {v w} h heq ↦ by
      obtain ⟨k, -, hk, hs⟩ := h
      rw [Prod.mk.injEq] at heq
      rcases lt_or_ge k K with hkK | hkK
      · exact hk (congrFun heq.1 ⟨k, hkK⟩)
      · rcases hs with hs | hs
        · exact hp v w (hs.mono (hN hkK)) heq.2
        · exact hp w v (hs.mono (hN hkK)) heq.2.symm
  simpa using c.colorable

end Graph

end

/--
Resolved false: Lambie-Hanson proved in ZFC that for every `f : ℕ → ℕ` there is a graph with
chromatic number `ℵ₁` all of whose subgraphs with chromatic number `k ≥ 3` have at least `f(k)`
vertices; with `f = F + 1` this defeats any `F` (Komjáth and Shelah had shown the negative answer
consistent). erdosproblems.com/110 lists the problem as disproved. Source: T. F. Bloom, Erdős
Problems, Problem #110, https://www.erdosproblems.com/110 (status DISPROVED); resolution: C.
Lambie-Hanson, On the growth rate of chromatic numbers of finite subgraphs, Adv. Math. (2020),
107176, Main Theorem: for every f : ℕ → ℕ there is a graph G with |G| = 2^ℵ₀ and χ(G) = ℵ₁ such that
every subgraph of chromatic number k ≥ 3 has at least f(k) vertices (erdosproblems.com/110),
https://www.erdosproblems.com/110.
-/
theorem smallFiniteSubgraphsOfEveryChromaticNumber_refuted :
    ¬ smallFiniteSubgraphsOfEveryChromaticNumber := by
  rintro ⟨F, hF⟩
  let N : ℕ →o ℕ := partialSups fun k ↦ 4 * F (2 ^ k * 3 + 1) + 4
  have hN : ∀ k, 4 * F (2 ^ k * 3 + 1) + 4 ≤ N k := le_partialSups _
  let Ω : Type := (ℵ₁ : Cardinal).ord.ToType
  have hΩ : ℵ₀ < Order.cof Ω := by
    rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord]
    exact aleph0_lt_aleph_one
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hF _ (interlacingGraph Ω N)
    (chromaticCardinal_interlacingGraph hΩ (mk_ord_toType _) fun k ↦ by have := hN k; omega))
  obtain ⟨W, hW, hχ⟩ := hn (2 ^ n * 3 + 1) (by have := n.lt_two_pow_self; omega)
  have hle := (colorable_induce_interlacingGraph N.monotone n W
    (by have := hN n; omega)).chromaticNumber_le
  rw [hχ] at hle
  exact absurd (Nat.cast_le.1 hle) (by omega)

end MathlibExt.GraphTheory.FiniteSubgraphChromaticGrowthErdosProblem110Wanted
