/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardinessDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to two-machine MPM flow shop with unit chains and total tardiness

`satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsTotalTardiness` uses one stage
restricted to the first machine. The proof composes the reductions from SAT to Clique and
from Clique to Independent Set with a construction using one chain per vertex.

Consider the first `k` chains to begin testing after their initial prefixes. The tardiness
budget forces these chains to meet every test deadline. Each edge gives its two endpoints
a common deadline with just one slot available. A compensating deadline keeps the sum of
deadlines equal across chains.
Conversely, given an independent set, run its chains in rounds, giving any selected endpoint
priority in each edge test. Run the remaining chains one at a time.

The graph encoding gives unary bounds on the vertex count and requested set size.
These bounds keep the lists of jobs and precedence arcs polynomial in the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness

open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan
  (IsPrecedenceSchedule completionTime StagesWellFormed Prec)
open Finset
open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev Shop := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Slot (n : ℕ) := Fin n × ℕ

private def grid {n : ℕ} (s : Finset (Fin n)) (w : ℕ) := s ×ˢ range w

private structure Plan {n : ℕ} (w : ℕ) (t : Slot n → ℕ) : Prop where
  unique : Set.InjOn t ↑(grid (univ : Finset (Fin n)) w)
  chain : ∀ v i j, i < j → j < w → t (v, i) < t (v, j)

private def before {α : Type} (s : Finset α) (t : α → ℕ) (x : α) :=
  (s.filter fun y => t y < t x).card

section Ranking

variable {α : Type} {s : Finset α} {t : α → ℕ} {x y : α}

private theorem before_lt (hx : x ∈ s) : before s t x < s.card := by
  apply card_lt_card
  exact ⟨filter_subset .., fun h => (lt_irrefl _ (mem_filter.mp (h hx)).2)⟩

private theorem before_mono (hx : x ∈ s) (h : t x < t y) :
    before s t x < before s t y := by
  apply card_lt_card
  refine ⟨fun a ha => ?_, fun hs => ?_⟩
  · obtain ⟨ha, hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha, hl.trans h⟩
  · exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨hx, h⟩))).2

private theorem before_inj (ht : Set.InjOn t ↑s) : Set.InjOn (before s t) ↑s := by
  intro a ha b hb e
  apply ht ha hb
  rcases lt_trichotomy (t a) (t b) with h | h | h
  · exact False.elim ((before_mono ha h).ne e)
  · exact h
  · exact False.elim ((before_mono hb h).ne e.symm)

private theorem ranks (ht : Set.InjOn t ↑s) : s.image (before s t) = range s.card := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun x hx => mem_range.mpr (before_lt hx)
  · rw [card_range, card_image_of_injOn (before_inj ht)]

private theorem sum_ranks (ht : Set.InjOn t ↑s) (f : ℕ → ℕ) :
    ∑ x ∈ s, f (before s t x) = ∑ i ∈ range s.card, f i := by
  conv_rhs => rw [← ranks ht, sum_image (before_inj ht)]

private theorem capacity (ht : Set.InjOn t ↑s) {b : ℕ}
    (h : ∀ x ∈ s, t x < b) : s.card ≤ b := by
  have hs : s.image t ⊆ range b := image_subset_iff.mpr fun x hx => mem_range.mpr (h x hx)
  simpa [card_image_of_injOn ht] using card_le_card hs

end Ranking

private def tri (n : ℕ) := n * (n - 1) / 2

private theorem tri_sum (n : ℕ) : ∑ i ∈ range n, i = tri n := by
  unfold tri
  rw [← sum_range_id_mul_two]
  omega

private def mass (n l q : ℕ) := (tri n * l + n * (l + 1)) * q + tri (n * q)

private theorem tri_mul (n q : ℕ) : tri (n * q) = tri n * q * q + n * tri q := by
  have twice (x : ℕ) : tri x * 2 + x = x * x := by
    rw [← tri_sum, sum_range_id_mul_two]
    cases x <;> simp; ring
  nlinarith only [twice (n * q), congrArg (· * q * q) (twice n),
    congrArg (n * ·) (twice q)]

private theorem mass_serial (n l q : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range q, (i * (l + q) + l + j + 1)) = mass n l q := by
  have row (i : ℕ) : (∑ j ∈ range q, (i * (l + q) + l + j + 1)) =
      q * (i * (l + q) + l) + tri q + q := by
    rw [sum_add_distrib, sum_add_distrib, tri_sum]
    simp
  simp only [row, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, ← sum_mul,
    tri_sum, mass, tri_mul n q]
  ring

section Accounting

variable {n l q k d : ℕ} {t : Slot n → ℕ}

@[simp] private theorem mem_grid {s : Finset (Fin n)} {p : Slot n} {w : ℕ} :
    p ∈ grid s w ↔ p.1 ∈ s ∧ p.2 < w := by simp [grid]

private theorem split_grid (s : Finset (Fin n)) (w : ℕ) (f : Slot n → ℕ) :
    (∑ p ∈ grid s w, f p) + (∑ p ∈ grid sᶜ w, f p) = ∑ p ∈ grid univ w, f p := by
  simp only [grid, sum_product]
  exact sum_add_sum_compl s _

private def tests (l : ℕ) (t : Slot n → ℕ) (p : Slot n) := t (p.1, l + p.2)

private def first (l : ℕ) (t : Slot n → ℕ) (v : Fin n) := t (v, l)

/- Before a test can finish, the machine must process the prefixes of all chains that
started testing earlier, this chain's prefix, and all earlier tests. The two ranks in
this bound have fixed sums even when the chains interleave. -/
private def score (s : Finset (Fin n)) (l q : ℕ) (t : Slot n → ℕ) (p : Slot n) :=
  before s (first l t) p.1 * l + (l + 1) + before (grid s q) (tests l t) p

private theorem first_inj (hp : Plan (l + q) t) (hq : 0 < q) (s : Finset (Fin n)) :
    Set.InjOn (first l t) ↑s := by
  intro u _ v _ h
  exact (Prod.mk.inj (hp.unique (x₁ := (u, l)) (x₂ := (v, l))
    (by simp [hq]) (by simp [hq]) h)).1

private theorem tests_inj (hp : Plan (l + q) t) (s : Finset (Fin n)) :
    Set.InjOn (tests l t) ↑(grid s q) := by
  rintro ⟨u, i⟩ hu ⟨v, j⟩ hv h
  simp only [mem_coe, mem_grid] at hu hv
  have e := hp.unique (x₁ := (u, l + i)) (x₂ := (v, l + j))
    (by simp [hu.2]) (by simp [hv.2]) h
  simpa using e

private theorem score_sum (hp : Plan (l + q) t) (hq : 0 < q) (s : Finset (Fin n)) :
    ∑ p ∈ grid s q, score s l q t p = mass s.card l q := by
  unfold score
  rw [sum_add_distrib, sum_ranks (tests_inj hp s) (fun i => i)]
  simp only [tri_sum, grid, card_product, card_range, sum_product, sum_const, smul_eq_mul,
    ← mul_sum]
  rw [sum_ranks (first_inj hp hq s) (fun i => i * l + (l + 1))]
  simp only [sum_add_distrib, ← sum_mul, tri_sum, sum_const, card_range, smul_eq_mul, mass]
  ring

private theorem score_le (hp : Plan (l + q) t) (p : Slot n) (hj : p.2 < q) :
    score univ l q t p ≤ tests l t p + 1 := by
  let a := univ.filter fun v => first l t v < first l t p.1
  let b := (grid (univ : Finset (Fin n)) q).filter fun x => tests l t x < tests l t p
  let c := grid (insert p.1 a) l
  have hc : c.card = (before univ (first l t) p.1 + 1) * l := by
    have h : p.1 ∉ a := by simp [a]
    simp [c, grid, card_insert_of_notMem h, a, before]
  have hc' : Set.InjOn t ↑c := hp.unique.mono (by
    intro x hx
    exact mem_grid.mpr ⟨mem_univ _, (mem_grid.mp hx).2.trans_le (by omega)⟩)
  have hb : Set.InjOn (tests l t) ↑b :=
    (tests_inj hp univ).mono (filter_subset _ _)
  have hd : Disjoint (c.image t) (b.image (tests l t)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, he⟩ := mem_image.mp hz'
    have h1 := (mem_grid.mp hx).2
    have h2 := (mem_grid.mp (mem_filter.mp hy).1).2
    have heq := hp.unique (x₁ := (y.1, l + y.2)) (x₂ := x)
      (by simp [h2]) (by simp [show x.2 < l + q by omega]) he
    have := congrArg Prod.snd heq
    change l + y.2 = x.2 at this
    omega
  have hsub : c.image t ∪ b.image (tests l t) ⊆ range (tests l t p) := by
    intro z hz
    apply mem_range.mpr
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨⟨v, j⟩, hv, rfl⟩ := mem_image.mp hz
      obtain ⟨hv, hlt⟩ := mem_grid.mp hv
      have hle : first l t v ≤ first l t p.1 := by
        rcases mem_insert.mp hv with h | h
        · exact le_of_eq (congrArg (first l t) h)
        · exact (mem_filter.mp h).2.le
      have hl : first l t p.1 ≤ tests l t p := by
        unfold first tests
        by_cases h : p.2 = 0
        · simp [h]
        · exact (hp.chain _ _ _ (by omega) (by omega)).le
      exact (hp.chain v j l hlt (by omega)).trans_le (hle.trans hl)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hx).2
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd, card_image_of_injOn hc', card_image_of_injOn hb, hc,
    card_range, Nat.succ_mul] at h
  change _ + b.card ≤ _ at h
  unfold score
  change _ + b.card ≤ _
  omega


private def budget (n k l q d : ℕ) := mass n l q - (mass k l q + (n - k) * d)

private def fee (l : ℕ) (t due : Slot n → ℕ) (p : Slot n) :=
  tests l t p + 1 - due p

private structure Dates (k l q d : ℕ) (due : Slot n → ℕ) : Prop where
  total : ∀ v, ∑ j ∈ range q, due (v, j) = d
  gap : ∀ p : Slot n, p.2 < q → due p + n * q ≤ k * l + l

private theorem dates_sum {due : Slot n → ℕ} (hd : Dates k l q d due)
    {s : Finset (Fin n)} (hs : s.card = k) :
    ∑ p ∈ grid sᶜ q, due p = (n - k) * d := by
  simp [grid, sum_product, hd.total, card_compl, hs]

private theorem pick {f : Fin n → ℕ} (hf : Set.InjOn f ↑(univ : Finset (Fin n)))
    (hk : k ≤ n) : ∃ s : Finset (Fin n), s.card = k ∧
      ∀ v, v ∈ s ↔ before univ f v < k := by
  let r := before univ f
  let s := univ.filter fun v => r v < k
  refine ⟨s, ?_, by simp [s, r]⟩
  have e : s.image r = range k := by
    ext j
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      exact mem_range.mpr (mem_filter.mp hv).2
    · intro h
      have h' : j ∈ univ.image r := by
        unfold r
        rw [ranks hf]
        simpa using (mem_range.mpr ((mem_range.mp h).trans_le hk) : j ∈ range n)
      obtain ⟨v, hv, rfl⟩ := mem_image.mp h'
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, mem_range.mp h⟩, rfl⟩
  have h := congrArg Finset.card e
  rwa [card_image_of_injOn ((before_inj hf).mono (subset_univ s)), card_range] at h

private theorem front_bound {due : Slot n → ℕ} (hp : Plan (l + q) t)
    (hd : Dates k l q d due) {s : Finset (Fin n)}
    (hs : ∀ v, v ∈ s ↔ before univ (first l t) v < k)
    (p : Slot n) (h : p ∈ grid s q) :
    score univ l q t p ≤ score s l q t p + fee l t due p ∧
    (score univ l q t p = score s l q t p + fee l t due p → tests l t p + 1 ≤ due p) := by
  obtain ⟨hv, hj⟩ := mem_grid.mp h
  have hf : before univ (first l t) p.1 = before s (first l t) p.1 := by
    unfold before
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun he => ⟨(hs v).mpr ((before_mono (mem_univ v) he).trans
      ((hs _).mp hv)), he⟩, And.right⟩
  unfold score fee
  rw [hf]
  by_cases hl : tests l t p < k * l + l
  · have he : before (grid univ q) (tests l t) p = before (grid s q) (tests l t) p := by
      unfold before
      congr 1
      ext x
      simp only [mem_filter, mem_grid, mem_univ, true_and]
      refine ⟨fun ⟨hx, hlt⟩ => ⟨⟨(hs _).mpr ?_, hx⟩, hlt⟩, fun h => ⟨h.1.2, h.2⟩⟩
      by_contra! hn
      have hh := score_le hp x hx
      unfold score at hh
      have := Nat.mul_le_mul_right l hn
      omega
    rw [he]
    omega
  · have hb := before_lt (t := tests l t) (s := grid univ q) (x := p) (by simp [hj])
    simp only [grid, card_product, card_range, card_univ, Fintype.card_fin] at hb
    have := hd.gap p hj
    unfold grid
    omega

/- Sum the bounds over the first k chains and their complement. A late test among the
first k makes the first bound strict, so total tardiness would exceed the budget. -/
private theorem timely {due : Slot n → ℕ} (hp : Plan (l + q) t)
    (hq : 0 < q) (hk : k ≤ n) (hd : Dates k l q d due)
    (hc : ∑ p ∈ grid univ q, fee l t due p ≤ budget n k l q d) :
    ∃ s : Finset (Fin n), s.card = k ∧ ∀ p ∈ grid s q, tests l t p + 1 ≤ due p := by
  obtain ⟨s, hs, he⟩ := pick (first_inj hp hq univ) hk
  refine ⟨s, hs, ?_⟩
  by_cases hb : mass n l q ≤ mass k l q + (n - k) * d
  · intro p h
    have hle : fee l t due p ≤ ∑ x ∈ grid univ q, fee l t due x :=
      single_le_sum (f := fee l t due) (fun _ _ => Nat.zero_le _)
        (mem_grid.mpr ⟨mem_univ _, (mem_grid.mp h).2⟩)
    unfold fee at hle hc
    unfold budget at hc
    omega
  intro p h
  by_contra hn
  have ha : (∑ x ∈ grid s q, score univ l q t x) <
      ∑ x ∈ grid s q, (score s l q t x + fee l t due x) := by
    have h' := front_bound hp hd he p h
    exact sum_lt_sum (fun x hx => (front_bound hp hd he x hx).1)
      ⟨p, h, lt_of_le_of_ne h'.1 (mt h'.2 hn)⟩
  have hr : (∑ x ∈ grid sᶜ q, score univ l q t x) ≤
      ∑ x ∈ grid sᶜ q, (due x + fee l t due x) := by
    apply sum_le_sum
    intro x hx
    have := score_le hp x (mem_grid.mp hx).2
    unfold fee
    omega
  rw [sum_add_distrib, score_sum hp hq, hs] at ha
  rw [sum_add_distrib, dates_sum hd hs] at hr
  have hm := split_grid s q (score univ l q t)
  rw [score_sum hp hq, card_univ, Fintype.card_fin] at hm
  rw [← split_grid s q] at hc
  unfold budget at hc
  omega

private theorem serial_cost {due : Slot n → ℕ} (hd : Dates k l q d due)
    {s : Finset (Fin n)} (hs : s.card = k)
    (he : ∀ p ∈ grid s q, tests l t p + 1 ≤ due p)
    (hr : ∀ p ∈ grid sᶜ q,
      tests l t p = (k + before sᶜ Fin.val p.1) * (l + q) + l + p.2) :
    ∑ p ∈ grid univ q, fee l t due p ≤ budget n k l q d := by
  have hz : ∑ p ∈ grid s q, fee l t due p = 0 :=
    sum_eq_zero fun p hp => Nat.sub_eq_zero_of_le (he p hp)
  rw [← split_grid s q, hz, zero_add]
  have heq : ∑ p ∈ grid sᶜ q, (fee l t due p + due p) =
      ∑ p ∈ grid sᶜ q, (tests l t p + 1) := by
    apply sum_congr rfl
    intro p hp
    unfold fee
    rw [Nat.sub_add_cancel]
    have hh := hd.gap p (mem_grid.mp hp).2
    rw [hr p hp, Nat.add_mul, Nat.mul_add k]
    omega
  rw [sum_add_distrib, dates_sum hd hs] at heq
  have hm : mass k l q + (∑ p ∈ grid sᶜ q, (tests l t p + 1)) = mass n l q := by
    have hk := s.card_le_univ
    rw [hs, Fintype.card_fin] at hk
    rw [← mass_serial, ← mass_serial]
    conv_rhs =>
      arg 1
      rw [← Nat.add_sub_of_le hk]
    rw [sum_range_add]
    congr 1
    rw [sum_congr rfl (fun x hx => congrArg (· + 1) (hr x hx)), grid, sum_product]
    have hi : Set.InjOn (@Fin.val n) ↑(sᶜ) := Fin.val_injective.injOn
    rw [sum_ranks hi (fun r => ∑ j ∈ range q, ((k + r) * (l + q) + l + j + 1)),
      card_compl, hs, Fintype.card_fin]
  unfold budget
  omega

end Accounting

/-! ## The edge tests -/

private def hit (es : Pairs) (r v : ℕ) : Bool :=
  ((es.drop r).take 1).any fun e => v == e.1 || v == e.2

private def rounds (es : Pairs) := (es.length + 1) * 3

private def pad (n k q : ℕ) := n * q + k * q + k + 1

/- Each block of three tests first synchronizes the selected chains, then gives an
endpoint just one more slot. The last test compensates the endpoint for the tighter
deadline. The extra block after the last edge ensures every chain has tests. -/
private def deadline (es : Pairs) (k l v j : ℕ) :=
  k * (l + j) +
    (if j % 3 = 1 then 1 + if hit es (j / 3) v then 0 else k
     else if j % 3 = 2 then k + if hit es (j / 3) v then k else 0
     else k)

private def dues (n : ℕ) (es : Pairs) (k l : ℕ) (p : Slot n) :=
  deadline es k l p.1 p.2

private def dueSum (k l m : ℕ) := m * (3 * (k * l) + 6 * k + 1) + 9 * k * tri m

private theorem sum_blocks (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (m * 3), f i =
      ∑ i ∈ range m, (f (i * 3) + f (i * 3 + 1) + f (i * 3 + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    ring

private theorem dates_ok (n k : ℕ) (es : Pairs) (l : ℕ) (hl : l = pad n k (rounds es)) :
    Dates k l (rounds es) (dueSum k l (es.length + 1)) (dues n es k l) := by
  constructor
  · intro v
    have block (i : ℕ) :
        deadline es k l v (i * 3) + deadline es k l v (i * 3 + 1) +
          deadline es k l v (i * 3 + 2) = 3 * (k * l) + 6 * k + 1 + 9 * k * i := by
      have h1 : (i * 3 + 1) / 3 = i := by omega
      have h2 : (i * 3 + 2) / 3 = i := by omega
      simp only [deadline, show (i * 3) % 3 = 0 by omega, show (i * 3 + 1) % 3 = 1 by omega,
        show (i * 3 + 2) % 3 = 2 by omega, h1, h2]
      cases hit es i v <;> simp <;> ring
    unfold rounds dues
    rw [sum_blocks]
    simp only [block]
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, tri_sum]
    rfl
  · intro p hj
    have h := Nat.mul_le_mul_left k hj
    rw [Nat.mul_succ] at h
    unfold pad at hl
    unfold dues deadline
    rw [Nat.mul_add]
    split_ifs <;> omega

private def Free {n : ℕ} (es : Pairs) (s : Finset (Fin n)) :=
  ∀ r, r < es.length + 1 → ∀ u ∈ s, ∀ v ∈ s, hit es r u → hit es r v → u = v

private theorem free_of_timely {n k l : ℕ} {es : Pairs} {s : Finset (Fin n)}
    {t : Slot n → ℕ} (hp : Plan (l + rounds es) t) (hs : s.card = k)
    (he : ∀ p ∈ grid s (rounds es), tests l t p + 1 ≤ dues n es k l p) :
    Free es s := by
  intro r hr u hu v hv eu ev
  by_contra hne
  let a := l + (r * 3 + 1)
  have ha : a < l + rounds es := by unfold a rounds; omega
  have h0 (x : Fin n) (hx : x ∈ s) : t (x, l + r * 3) < k * a + 1 := by
    have h := he (x, r * 3) (by simp [hx, rounds]; omega)
    simp only [tests, dues, deadline, show (r * 3) % 3 = 0 by omega, Nat.mul_add] at h
    norm_num at h
    unfold a
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have h1 (x : Fin n) (hx : x ∈ s) (e : hit es r x) : t (x, a) < k * a + 1 := by
    have h := he (x, r * 3 + 1) (by simp [hx, rounds]; omega)
    simp only [tests, dues, deadline, show (r * 3 + 1) % 3 = 1 by omega,
      show (r * 3 + 1) / 3 = r by omega, e, ite_true, add_zero] at h
    exact h
  let z := insert (u, a) (insert (v, a) (grid s a))
  have hc : z.card = k * a + 2 := by
    have hv' : (v, a) ∉ grid s a := by simp
    have hu' : (u, a) ∉ insert (v, a) (grid s a) := by simp [hne]
    unfold z
    rw [card_insert_of_notMem hu', card_insert_of_notMem hv']
    simp [grid, hs]
  have hsub : z ⊆ grid univ (l + rounds es) := by
    intro p h
    simp only [z, mem_insert, mem_grid] at h
    rcases h with rfl | rfl | h
    · exact mem_grid.mpr ⟨mem_univ _, ha⟩
    · exact mem_grid.mpr ⟨mem_univ _, ha⟩
    · exact mem_grid.mpr ⟨mem_univ _, h.2.trans ha⟩
  have hcap : z.card ≤ k * a + 1 := by
    apply capacity (hp.unique.mono hsub)
    rintro ⟨x, j⟩ h
    simp only [z, mem_insert, mem_grid] at h
    rcases h with h | h | ⟨hx, hj⟩
    · rw [h]; exact h1 u hu eu
    · rw [h]; exact h1 v hv ev
    · change j < a at hj
      have h := h0 x hx
      by_cases hj' : j = l + r * 3
      · rwa [hj']
      · unfold a at hj
        exact (hp.chain x j (l + r * 3) (by omega) (by omega)).trans h
  omega

section Construction

variable {n k l : ℕ} {es : Pairs} {s : Finset (Fin n)}

private def priority (es : Pairs) (r : ℕ) (v : Fin n) :=
  if hit es r v then v.val else n + v.val

private theorem priority_inj (es : Pairs) (r : ℕ) :
    Set.InjOn (priority (n := n) es r) ↑s := by
  intro v _ u _ h
  unfold priority at h
  split_ifs at h <;> omega

private def start (es : Pairs) (s : Finset (Fin n)) (k l : ℕ) (p : Slot n) :=
  if p.1 ∈ s then k * p.2 + before s (priority es ((p.2 - l) / 3)) p.1
  else (k + before sᶜ Fin.val p.1) * (l + rounds es) + p.2

private theorem block_lt {a b w i j : ℕ} (h : a < b) (hi : i < w) :
    a * w + i < b * w + j := by
  have := Nat.mul_le_mul_right w h
  rw [Nat.succ_mul] at this
  omega

private theorem unpair {a b w i j : ℕ} (hi : i < w) (hj : j < w)
    (he : a * w + i = b * w + j) : a = b ∧ i = j := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((block_lt h hi).ne he)
  · subst a; exact ⟨rfl, Nat.add_left_cancel he⟩
  · exact False.elim ((block_lt h hj).ne he.symm)

private theorem front_lt (hs : s.card = k) {v : Fin n} (hv : v ∈ s)
    {i : ℕ} (hi : i < l + rounds es) :
    start es s k l (v, i) < k * (l + rounds es) := by
  simp only [start, hv, ite_true]
  have h := before_lt (t := priority es ((i - l) / 3)) hv
  rw [hs] at h
  have := Nat.mul_le_mul_left k hi
  rw [Nat.mul_succ] at this
  omega

private theorem back_le {v : Fin n} (hv : v ∉ s) (i : ℕ) :
    k * (l + rounds es) ≤ start es s k l (v, i) := by
  simp only [start, hv, ite_false, Nat.add_mul]
  omega

private theorem planned (hs : s.card = k) : Plan (l + rounds es) (start es s k l) := by
  constructor
  · rintro ⟨v, i⟩ hi ⟨u, j⟩ hj e
    simp only [mem_coe, mem_grid, mem_univ, true_and] at hi hj
    by_cases hv : v ∈ s <;> by_cases hu : u ∈ s
    · simp only [start, hv, hu, ite_true, mul_comm k] at e
      have hv' := before_lt (t := priority es ((i - l) / 3)) hv
      have hu' := before_lt (t := priority es ((j - l) / 3)) hu
      rw [hs] at hv' hu'
      obtain ⟨rfl, he⟩ := unpair hv' hu' e
      exact Prod.ext (before_inj (priority_inj ..) hv hu he) rfl
    · exact False.elim ((front_lt hs hv hi).not_ge ((back_le hu j).trans e.ge))
    · exact False.elim ((front_lt hs hu hj).not_ge ((back_le hv i).trans e.le))
    · simp only [start, hv, hu, ite_false] at e
      obtain ⟨h, rfl⟩ := unpair hi hj e
      exact Prod.ext (before_inj Fin.val_injective.injOn (mem_compl.mpr hv)
        (mem_compl.mpr hu) (Nat.add_left_cancel h)) rfl
  · intro v i j h _
    by_cases hv : v ∈ s
    · simp only [start, hv, ite_true, mul_comm k]
      exact block_lt h (hs ▸ before_lt hv)
    · simp [start, hv, h]

private theorem front_ok (hs : s.card = k) (hf : Free es s) (p : Slot n)
    (hp : p ∈ grid s (rounds es)) :
    tests l (start es s k l) p + 1 ≤ dues n es k l p := by
  obtain ⟨hv, hj⟩ := mem_grid.mp hp
  have hb := before_lt (t := priority es (p.2 / 3)) hv
  rw [hs] at hb
  simp only [tests, start, hv, ite_true, Nat.add_sub_cancel_left, dues, deadline]
  by_cases hh : hit es (p.2 / 3) p.1
  · have hz : before s (priority es (p.2 / 3)) p.1 = 0 := by
      rw [before, card_eq_zero, filter_eq_empty_iff]
      intro u hu
      by_cases he : hit es (p.2 / 3) u
      · rw [hf _ (by unfold rounds at hj; omega) _ hu _ hv he hh]
        exact lt_irrefl _
      · simp only [priority, he, hh, Bool.false_eq_true, ite_true, ite_false]
        omega
    simp only [hz, hh, ite_true]
    split_ifs <;> omega
  · simp only [hh, Bool.false_eq_true, ite_false]
    split_ifs <;> omega

end Construction

/-! ## Encoding rectangular arrays of chains as one-stage flow shops -/

private def links (n w : ℕ) : Pairs :=
  ((List.range (n * w - 1)).filter fun i => decide (i / w = (i + 1) / w)).map
    fun i => (i, i + 1)

private theorem link_iff (n w i j : ℕ) :
    (i, j) ∈ links n w ↔ j = i + 1 ∧ j < n * w ∧ i / w = j / w := by
  by_cases h : j = i + 1
  · subst j
    simp [links, show i < n * w - 1 ↔ i + 1 < n * w by omega]
  · simp [links, h, Ne.symm h]

private def shop (n w : ℕ) (f : ℕ → ℕ → ℕ) (b : ℕ) : Shop :=
  ([[0]], (List.range (n * w)).map fun i => f (i / w) (i % w), links n w, b)

private theorem shop_valid (n w : ℕ) (f : ℕ → ℕ → ℕ) (b : ℕ) :
    WellFormed (shop n w f b) := by
  refine ⟨by simp [StagesWellFormed, shop], by simp [shop], ?_⟩
  simp only [shop, List.length_map, List.length_range]
  refine ⟨List.Nodup.map (f := fun i : ℕ => (i, i + 1))
    (fun _ _ h => (Prod.mk.inj h).1) (List.nodup_range.filter _), ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ h
    obtain ⟨rfl, h, _⟩ := (link_iff ..).mp h
    exact ⟨by change i < n * w; omega, h⟩
  · rintro ⟨i, j⟩ h ⟨u, v⟩ h' (rfl : i = u)
    rw [((link_iff ..).mp h).1, ((link_iff ..).mp h').1]
  · rintro ⟨i, j⟩ h ⟨u, v⟩ h' (rfl : j = v)
    have := ((link_iff ..).mp h).1
    have := ((link_iff ..).mp h').1
    congr 1
    omega
  · have inc {i j : ℕ} (h : Relation.TransGen (fun i j => (i, j) ∈ links n w) i j) :
        i < j := by
      induction h with
      | single e => rw [((link_iff ..).mp e).1]; omega
      | tail _ e ih => rw [((link_iff ..).mp e).1]; omega
    exact fun i h => lt_irrefl i (inc h)

private theorem finish_one {n : ℕ} (σ : Fin n → Fin 1 → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) σ j = σ j 0 + 1 := by
  simp [completionTime, Finset.univ_unique]

private theorem one_stage (ds : List ℕ) (arcs : Pairs) (b : ℕ) :
    MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible ([[0]], ds, arcs, b) ↔
    ∃ t : Fin ds.length → ℕ, Function.Injective t ∧
      (∀ i j, (i.val, j.val) ∈ arcs → t i < t j) ∧
      ∑ i, (t i + 1 - ds.get i) ≤ b := by
  change (∃ σ : Fin ds.length → Fin 1 → ℕ, ∃ a : Fin ds.length → Fin 1 → Fin 2,
    IsPrecedenceSchedule 2 [[0]] arcs σ a ∧
      ∑ i, (completionTime (fun _ _ => 1) σ i - ds.get i) ≤ b) ↔ _
  constructor
  · rintro ⟨σ, a, ⟨⟨hm, _, hu⟩, ha⟩, hc⟩
    refine ⟨fun i => σ i 0, ?_, ?_, ?_⟩
    · intro i j he
      by_contra hn
      have h0 (x : Fin ds.length) : a x 0 = 0 := by
        apply Fin.ext
        simpa using hm x 0
      have h := hu i 0 j 0 (by simp [hn]) ((h0 i).trans (h0 j).symm)
      exact (disjoint_left.mp h) (a := σ i 0) (by simp) (by simp [he])
    · intro i j h
      exact (finish_one σ i).symm.le.trans (ha i j h 0)
    · simpa only [finish_one] using hc
  · rintro ⟨t, ht, ha, hc⟩
    refine ⟨fun i _ => t i, fun _ _ => 0, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro i s
      obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) s 0
      simp
    · intro i s hs
      change s.val + 1 < 1 at hs
      omega
    · intro i s j r h _
      rw [disjoint_left]
      intro x hx hy
      simp only [mem_Ico] at hx hy
      have he : t i = t j := by omega
      exact h (Prod.ext (ht he) (Subsingleton.elim (α := Fin 1) s r))
    · intro i j h _
      exact (finish_one (fun i _ => t i) i).le.trans (ha i j h)
    · simpa only [finish_one] using hc

private def cost {n : ℕ} (w : ℕ) (t : Slot n → ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ v : Fin n, ∑ j ∈ range w, (t (v, j) + 1 - f v j)

private theorem shop_iff (n w : ℕ) (f : ℕ → ℕ → ℕ) (b : ℕ) :
    MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible (shop n w f b) ↔
      ∃ t : Slot n → ℕ, Plan w t ∧ cost w t f ≤ b := by
  let ds := (shop n w f b).2.1
  have len : ds.length = n * w := by simp [ds, shop]
  let e : Fin n × Fin w ≃ Fin ds.length := finProdFinEquiv.trans (finCongr len.symm)
  have val (v : Fin n) (j : Fin w) : (e (v, j)).val = v.val * w + j.val := by
    simp [e, finProdFinEquiv_apply_val, add_comm, mul_comm]
  have coords (v : Fin n) (j : Fin w) :
      (e (v, j)).val / w = v.val ∧ (e (v, j)).val % w = j.val := by
    rw [val, Nat.add_comm, Nat.mul_comm]
    have hw := Nat.zero_lt_of_lt j.isLt
    simp [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
  have amount (g : Fin ds.length → ℕ) (t : Slot n → ℕ)
      (h : ∀ v (j : Fin w), g (e (v, j)) = t (v, j.val)) :
      (∑ i, (g i + 1 - ds.get i)) = cost w t f := by
    rw [← e.sum_comp, Fintype.sum_prod_type, cost]
    apply sum_congr rfl
    intro v _
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    have hd : ds.get (e (v, j)) = f v j := by
      simp only [List.get_eq_getElem, ds, shop, List.getElem_map, List.getElem_range]
      exact congrArg₂ f (coords v j).1 (coords v j).2
    rw [h, hd]
  unfold shop
  rw [one_stage]
  constructor
  · rintro ⟨g, hg, ha, hc⟩
    let t : Slot n → ℕ := fun p => if h : p.2 < w then g (e (p.1, ⟨p.2, h⟩)) else 0
    have eq (v : Fin n) (j : Fin w) : g (e (v, j)) = t (v, j.val) := by simp [t]
    refine ⟨t, ⟨?_, ?_⟩, (amount g t eq) ▸ hc⟩
    · rintro ⟨u, i⟩ hi ⟨v, j⟩ hj he
      simp only [mem_coe, mem_grid] at hi hj
      have h := e.injective (hg ((eq u ⟨i, hi.2⟩).trans (he.trans (eq v ⟨j, hj.2⟩).symm)))
      exact Prod.ext (Prod.mk.inj h).1 (congrArg Fin.val (Prod.mk.inj h).2)
    · intro v i j hij hj
      induction j with
      | zero => omega
      | succ j ih =>
        have hlt : j < w := by omega
        have h : t (v, j) < t (v, j + 1) := by
          rw [← eq v ⟨j, hlt⟩, ← eq v ⟨j + 1, hj⟩]
          apply ha
          rw [link_iff]
          refine ⟨?_, ?_, ((coords v _).1.trans (coords v _).1.symm)⟩
          · simp [val, add_assoc]
          · exact (e (v, ⟨j + 1, hj⟩)).isLt.trans_eq len
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with h' | h'
        · rwa [h']
        · exact (ih h' hlt).trans h
  · rintro ⟨t, hp, hc⟩
    let g : Fin ds.length → ℕ := fun i => t ((e.symm i).1, (e.symm i).2.val)
    have eq (v : Fin n) (j : Fin w) : g (e (v, j)) = t (v, j.val) := by simp [g]
    refine ⟨g, ?_, ?_, (amount g t eq).symm ▸ hc⟩
    · intro x y
      obtain ⟨⟨v, i⟩, rfl⟩ := e.surjective x
      obtain ⟨⟨u, j⟩, rfl⟩ := e.surjective y
      rw [eq, eq]
      intro h
      have hh := hp.unique (x₁ := (v, i.val)) (x₂ := (u, j.val)) (by simp) (by simp) h
      exact congrArg e (Prod.ext (Prod.mk.inj hh).1 (Fin.ext (Prod.mk.inj hh).2))
    · intro x y
      obtain ⟨⟨v, i⟩, rfl⟩ := e.surjective x
      obtain ⟨⟨u, j⟩, rfl⟩ := e.surjective y
      rw [link_iff, (coords v i).1, (coords u j).1, eq, eq]
      rintro ⟨h, _, hv⟩
      obtain rfl := Fin.ext hv
      rw [val, val] at h
      exact hp.chain _ _ _ (by omega) j.isLt

private def date (n k l : ℕ) (es : Pairs) (v i : ℕ) :=
  if i < l then n * (l + rounds es) else deadline es k l v (i - l)

private def make (n k : ℕ) (es : Pairs) : Shop :=
  let q := rounds es
  let l := pad n k q
  shop n (l + q) (date n k l es) (budget n k l q (dueSum k l (es.length + 1)))

private theorem cost_split {n : ℕ} (k l : ℕ) (es : Pairs) (t : Slot n → ℕ) :
    cost (l + rounds es) t (date n k l es) =
      (∑ p ∈ grid univ l, (t p + 1 - n * (l + rounds es))) +
        ∑ p ∈ grid univ (rounds es), fee l t (dues n es k l) p := by
  simp only [cost, sum_range_add, grid, sum_product, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro i hi
    rw [date, ite_eq_left (mem_range.mp hi)]
  · simp [fee, tests, dues, date]

private theorem make_correct (n k : ℕ) (es : Pairs) (hk : k ≤ n) :
    mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec (bitEncode (make n k es)) = true ↔
      ∃ s : Finset (Fin n), s.card = k ∧ Free es s := by
  let l := pad n k (rounds es)
  have hd := dates_ok n k es l rfl
  have hq : 0 < rounds es := by unfold rounds; omega
  simp only [mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec, bitDecode_bitEncode,
    decide_eq_true_eq, make, shop_valid, true_and, shop_iff, cost_split]
  constructor
  · rintro ⟨t, hp, hc⟩
    obtain ⟨s, hs, he⟩ := timely hp hq hk hd ((Nat.le_add_left _ _).trans hc)
    exact ⟨s, hs, free_of_timely hp hs he⟩
  · rintro ⟨s, hs, hf⟩
    let t := start es s k l
    refine ⟨t, planned hs, ?_⟩
    have hz : ∑ p ∈ grid univ l, (t p + 1 - n * (l + rounds es)) = 0 := by
      apply sum_eq_zero
      rintro ⟨v, i⟩ hi
      apply Nat.sub_eq_zero_of_le
      have hj : i < l + rounds es := (mem_grid.mp hi).2.trans_le (Nat.le_add_right ..)
      by_cases hv : v ∈ s
      · exact (front_lt hs hv hj).trans_le (Nat.mul_le_mul_right _ hk)
      · have h := before_lt (t := Fin.val) (mem_compl.mpr hv)
        rw [card_compl, Fintype.card_fin, hs] at h
        simp only [t, start, hv, ite_false]
        exact block_lt (b := n) (j := 0) (by omega) hj
    rw [hz, zero_add]
    apply serial_cost hd hs (front_ok hs hf)
    intro p hp
    have hv := mem_compl.mp (mem_grid.mp hp).1
    simp [tests, start, hv, add_assoc]

/-! ## Recovering the graph from its pair bits -/

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction

private theorem hit_at {es : Pairs} {r : ℕ} (hr : r < es.length) (u : ℕ) :
    hit es r u ↔ u = es[r].1 ∨ u = es[r].2 := by
  rw [hit, List.drop_eq_getElem_cons hr]
  change [es[r]].any (fun e => u == e.1 || u == e.2) = true ↔ _
  simp

private theorem independent {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (s : Finset (Fin n)) :
    (toGraph n bits).IsNIndepSet k s ↔ s.card = k ∧ Free (edgesOfBits n bits) s := by
  rw [SimpleGraph.isNIndepSet_iff, and_comm]
  apply and_congr_right
  intro _
  let es := edgesOfBits n bits
  constructor
  · intro h r _ u hu v hv xu xv
    by_cases hr : r < es.length
    · have he := List.getElem_mem hr
      have hi := edge_increasing he
      have ha := (mem_edges hb hi.1 hi.2).mp he
      have eu := (hit_at hr u).mp xu
      have ev := (hit_at hr v).mp xv
      by_contra hne
      apply h hu hv hne
      refine ⟨hne, ?_⟩
      rcases eu with eu | eu <;> rcases ev with ev | ev
      · exact (hne (Fin.ext (eu.trans ev.symm))).elim
      · rw [eu, ev]
        exact ha
      · rw [adjBits_comm, eu, ev]
        exact ha
      · exact (hne (Fin.ext (eu.trans ev.symm))).elim
    · change hit es r u = true at xu
      simp [hit, List.drop_eq_nil_of_le (le_of_not_gt hr)] at xu
  · intro hf
    have forbid (u v : Fin n) (hu : u ∈ s) (hv : v ∈ s) (hlt : u.val < v.val)
        (ha : adjBits n bits u v = true) : False := by
      have hm : (u.val, v.val) ∈ es := (mem_edges hb hlt v.isLt).mpr ha
      obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.mp hm
      have heq := hf r (by change r < es.length + 1; omega) u hu v hv
        ((hit_at hr _).mpr (Or.inl (congrArg Prod.fst he.symm)))
        ((hit_at hr _).mpr (Or.inr (congrArg Prod.snd he.symm)))
      exact hlt.ne (congrArg Fin.val heq)
    intro u hu v hv hne ha
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact forbid u v hu hv h ha.2
    · exact forbid v u hv hu h (by rw [adjBits_comm]; exact ha.2)

/-! ## Polynomial-time construction -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

section Raw

variable {A : Type} [MetaMathlibExt.BitstringEncoding A]
  {n k l q d i j : A → ℕ} {es : A → Pairs}

private theorem raw_tri (hn : PolyRaw n) : PolyRaw (fun x => tri (n x)) :=
  (hn.natMul (hn.natSub (.const 1))).natDiv (.const 2)

private theorem raw_mass (hn : PolyRaw n) (hl : PolyRaw l) (hq : PolyRaw q) :
    PolyRaw (fun x => mass (n x) (l x) (q x)) :=
  ((((raw_tri hn).natMul hl).natAdd (hn.natMul (hl.natAdd (.const 1)))).natMul hq).natAdd
    (raw_tri (hn.natMul hq))

private theorem raw_budget (hn : PolyRaw n) (hk : PolyRaw k) (hl : PolyRaw l)
    (hq : PolyRaw q) (hd : PolyRaw d) :
    PolyRaw (fun x => budget (n x) (k x) (l x) (q x) (d x)) :=
  (raw_mass hn hl hq).natSub ((raw_mass hk hl hq).natAdd ((hn.natSub hk).natMul hd))

private theorem raw_sum (hk : PolyRaw k) (hl : PolyRaw l) (hm : PolyRaw n) :
    PolyRaw (fun x => dueSum (k x) (l x) (n x)) :=
  (hm.natMul ((((PolyRaw.const 3).natMul (hk.natMul hl)).natAdd
    ((PolyRaw.const 6).natMul hk)).natAdd (.const 1))).natAdd
      (((PolyRaw.const 9).natMul hk).natMul (raw_tri hm))

private theorem raw_hit (he : PolyRaw es) (hr : PolyRaw i) (hv : PolyRaw j) :
    PolyRaw (fun x => hit (es x) (i x) (j x)) := by
  let test (x : A) (e : ℕ × ℕ) := j x == e.1 || j x == e.2
  have ht : PolyRaw (fun p : A × (ℕ × ℕ) => test p.1 p.2) :=
    PolyRaw.boolOp (· || ·)
      (((PolyRaw.fst.comp hv).pair PolyRaw.snd_fst).comp PolyRaw.natEq)
      (((PolyRaw.fst.comp hv).pair PolyRaw.snd_snd).comp PolyRaw.natEq)
  have hs := (he.pair hr).comp PolyRaw.dropTakeOne
  have hm := PolyRaw.listFlatMap (f := fun x e => if test x e then [true] else []) hs
    (ht.ite (.const [true]) .nil)
  refine (((PolyRaw.const 0).pair (hm.comp PolyRaw.length)).comp PolyRaw.natLt).congr
    fun x => ?_
  unfold hit
  change decide (0 < (((es x).drop (i x)).take 1 |>.flatMap
    (fun e => if test x e then [true] else [])).length) = _
  cases (es x).drop (i x) with
  | nil => rfl
  | cons e rest =>
    change decide (0 < ([e].flatMap (fun a => if test x a then [true] else [])).length) =
      [e].any (test x)
    cases h : test x e <;> simp [h]

private theorem raw_deadline (he : PolyRaw es) (hk : PolyRaw k) (hl : PolyRaw l)
    (hv : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => deadline (es x) (k x) (l x) (i x) (j x)) := by
  have hmod : PolyRaw (fun x => j x % 3) :=
    (hj.pair (.const 3)).comp BinaryNatArith.natMod_raw
  have hit' := raw_hit he (hj.natDiv (.const 3)) hv
  have h1 := (hmod.pair (.const 1)).comp PolyRaw.natEq
  have h2 := (hmod.pair (.const 2)).comp PolyRaw.natEq
  refine ((hk.natMul (hl.natAdd hj)).natAdd
    (h1.ite ((PolyRaw.const 1).natAdd (hit'.ite (.const 0) hk))
      (h2.ite (hk.natAdd (hit'.ite hk (.const 0))) hk))).congr fun x => ?_
  simp [deadline]

private theorem raw_date (he : PolyRaw es) (hn : PolyRaw n) (hk : PolyRaw k)
    (hl : PolyRaw l) (hv : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => date (n x) (k x) (l x) (es x) (i x) (j x)) := by
  have hq := ((he.comp PolyRaw.length).natAdd (.const 1)).natMul (.const 3)
  exact (((hj.pair hl).comp PolyRaw.natLt).ite (hn.natMul (hl.natAdd hq))
    (raw_deadline he hk hl hv (hj.natSub hl))).congr fun x => by simp [date, rounds]

private theorem raw_links {w : A → ℕ} (hw : PolyRaw w)
    (hr : PolyRaw (fun x => List.range (n x * w x - 1))) :
    PolyRaw (fun x => links (n x) (w x)) := by
  have hi : PolyRaw (fun p : A × ℕ => p.2) := PolyRaw.snd
  have hj := hi.natAdd (.const 1)
  have hd := PolyRaw.fst (β := ℕ) |>.comp hw
  have htest := ((hi.natDiv hd).pair (hj.natDiv hd)).comp PolyRaw.natEq
  refine (PolyRaw.listFlatMap (f := fun x i =>
    if decide (i / w x = (i + 1) / w x) then [(i, i + 1)] else []) hr
      (htest.ite (hi.pair hj).singleton .nil)).congr fun x => ?_
  unfold links
  generalize List.range (n x * w x - 1) = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    split <;> simp

private theorem raw_make (hn : PolyRaw n) (hk : PolyRaw k) (he : PolyRaw es)
    (bound : ∀ x, n x ≤ (bitEncode x).length ∧ k x ≤ (bitEncode x).length ∧
      (es x).length ≤ (bitEncode x).length) :
    PolyRaw (fun x => make (n x) (k x) (es x)) := by
  let r := fun x => rounds (es x)
  let a := fun x => pad (n x) (k x) (r x)
  let w := fun x => a x + r x
  have hm := (he.comp PolyRaw.length).natAdd (.const 1)
  have hr : PolyRaw r := hm.natMul (.const 3)
  have ha : PolyRaw a :=
    (((hn.natMul hr).natAdd (hk.natMul hr)).natAdd hk).natAdd (.const 1)
  have hw : PolyRaw w := ha.natAdd hr
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + 1) * Polynomial.C 3
  let B := X * (X * Q + X * Q + X + 1 + Q)
  have hb (x : A) : n x * w x ≤ B.eval (bitEncode x).length := by
    obtain ⟨hn', hk', he'⟩ := bound x
    simp only [B, Q, X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, w, a, pad, r, rounds]
    gcongr
  have jobs := hn.natMul hw
  have arcs := raw_links (n := n) hw
    ((jobs.natSub (.const 1)).range B fun x => (Nat.sub_le _ _).trans (hb x))
  have hi : PolyRaw (fun p : A × ℕ => p.2) := PolyRaw.snd
  have hd := PolyRaw.fst (β := ℕ) |>.comp hw
  have row := hi.natDiv hd
  have col : PolyRaw (fun p : A × ℕ => p.2 % w p.1) :=
    (hi.pair hd).comp BinaryNatArith.natMod_raw
  have dates := PolyRaw.listMap
    (f := fun x i => date (n x) (k x) (a x) (es x) (i / w x) (i % w x))
    (jobs.range B hb) (raw_date (.comp .fst he) (.comp .fst hn) (.comp .fst hk)
      (.comp .fst ha) row col)
  have total := raw_budget hn hk ha hr (raw_sum hk ha hm)
  exact (PolyRaw.const [[(0 : ℕ)]]).pair (dates.pair (arcs.pair total))

end Raw

/- Retaining the unary graph input bounds both binary parameters even for an arbitrary
tuple passed to the raw map. On a genuine graph the truncations have no effect. -/
private abbrev Input := List Bool × ℕ × Pairs × ℕ × ℕ

private def convertGraph (z : Input) : Shop :=
  let n := min z.2.1 z.1.length
  let k := min z.2.2.2.1 z.1.length
  if n < k then ([], [], [], 0) else make n k z.2.2.1

private theorem raw_convert : PolyRaw convertGraph := by
  have hl : PolyRaw (fun z : Input => z.1.length) := PolyRaw.fst.comp PolyRaw.length
  have clamp {u : Input → ℕ} (hu : PolyRaw u) :
      PolyRaw (fun z => min (u z) z.1.length) :=
    (((hu.pair hl).comp PolyRaw.natLt).ite hu hl).congr fun z => by
      simp only [decide_eq_true_eq]
      split <;> omega
  have hn := clamp (u := fun z => z.2.1) PolyRaw.snd_fst
  have hk := clamp (u := fun z => z.2.2.2.1) (PolyRaw.snd_snd.comp PolyRaw.snd_fst)
  have he : PolyRaw (fun z : Input => z.2.2.1) := PolyRaw.snd.comp PolyRaw.snd_fst
  have hm := raw_make hn hk he (by
    rintro ⟨x, n, es, k, m⟩
    have hx := PolyRaw.length_le_encode_list x
    have hes := PolyRaw.length_le_encode_list es
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
    omega)
  exact (((hn.pair hk).comp PolyRaw.natLt).ite (.const ([], [], [], 0)) hm).congr
    fun z => by simp [convertGraph]

private theorem convert_correct (k n : ℕ) (bits : List Bool)
    (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec (bitEncode
        (convertGraph (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2))) = true := by
  have hn : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
  have hk : k ≤ (encodeKG k n bits).length := by simp [encodeKG]
  simp only [convertGraph, min_eq_left hn, min_eq_left hk]
  by_cases h : n < k
  · have impossible : ¬ ∃ s, (toGraph n bits).IsNIndepSet k s := by
      rintro ⟨s, hs⟩
      have hu := card_le_univ s
      rw [Fintype.card_fin, hs.card_eq] at hu
      omega
    simp [h, impossible, mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec,
      WellFormed, StagesWellFormed]
  · rw [ite_eq_right h, make_correct _ _ _ (le_of_not_gt h)]
    exact exists_congr fun s => independent hb s

/- The graph serializer returns the empty string precisely on parsing or length errors.
Its fourth field, the clique threshold, is ignored by the scheduling construction. -/
private theorem from_independent : PolyManyOneRed indSetDec
    mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec := by
  obtain ⟨F, hF, he⟩ := raw_convert
  have hg := isPolyTime_cliqueToDensest
  have hp := polyPack (polyEncode (α := List Bool)) hg
  refine ⟨_, polyIte (hg.comp polyIsEmpty) (polyConst []) (hp.comp hF), ?_⟩
  intro x
  have empty : mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec [] = false := rfl
  simp only [Function.comp_apply]
  cases hx : decodeKG x with
  | none =>
    have hz : cliqueToDensest x = [] := by simp [cliqueToDensest, hx]
    rw [hz]
    exact (kgDec_of_decodeKG_eq_none hx).trans empty.symm
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [indSetDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · let g := (n, edgesOfBits n bits, k, k.choose 2)
      have hg' : cliqueToDensest (encodeKG k n bits) = bitEncode g := by
        simp [cliqueToDensest, hb, g]
      have hne : (bitEncode g).isEmpty = false := by
        have hlen : 0 < (bitEncode g).length := by
          rw [PolyRaw.encode_prod, List.length_append, length_delimit]
          omega
        cases h : bitEncode g with
        | nil => simp [h] at hlen
        | cons => rfl
      rw [hg', hne]
      simp only [hb, true_and, Bool.false_eq_true, ite_false]
      rw [← PolyRaw.encode_pair, he]
      exact convert_correct k n bits hb
    · simp [cliqueToDensest, hb, empty]

/-- **SAT reduces to MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification ("Single-machine
problem": Leung and Young (1990), `1|chains;p_i=1|ΣT_i`); Brucker (2007), Chapter 10 (model). -/
public theorem satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec
    := by
  exact (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    from_independent

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness
