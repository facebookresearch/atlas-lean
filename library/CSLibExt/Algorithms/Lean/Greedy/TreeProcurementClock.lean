/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.GraphicMatroid
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Descending procurement with serial dropouts and forced-edge purchases

The state is the surviving family of feasible trees. A withdrawal deletes all trees using
the edge if any alternative survives. An edge present in every remaining tree is already
bought: retaining it in every completion represents its contraction without losing edge
labels. Bridges present at the opening are bought at the opening price. At a tied event
process one edge, buy all newly forced edges, then process the next edge at the same price.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–272 and Exercise 15.4, p. 285. The exercise asks for agreement with minimum-cost procurement and its incentives. The finite completion-state implementation, serial ties and certificates below are proved here.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.TreeProcurement

open Finset Function

variable {E : Type*} [DecidableEq E]

/-- **Exchange condition for feasible procurement sets.**
For two feasible bases, each edge used only by the first can be replaced by an edge used
only by the second to produce another feasible basis. The finite family keeps its edge
identities even when some edges have already been bought.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–271 (spanning-tree feasibility). The family-level exchange formulation and its application to the clock are proved here. -/
def Exchange (F : Finset (Finset E)) : Prop := ∀ A ∈ F, ∀ B ∈ F, ∀ x ∈ A, x ∉ B →
  ∃ y ∈ B, y ∉ A ∧ insert y (A.erase x) ∈ F

/-- **A serial dropout step on the surviving completions.**
When an edge's withdrawal price is reached, discard the completions using it if any completion
can avoid it. Otherwise the edge is already forced and the state is unchanged. Multiple
withdrawals at a price are processed separately, never as simultaneous irrevocable removals.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, p. 271 (withdrawal and bridge contraction). The serial update on feasible completions and its invariants are proved here. -/
def withdraw (F : Finset (Finset E)) (x : E) :=
  if (F.filter (fun A => x ∉ A)).Nonempty then F.filter (fun A => x ∉ A) else F

/-- **Completed purchase after the descending withdrawal list.**
Process reported dropout events from highest to lowest price. At the end return a surviving
basis. With a nonempty initial family and all edges processed the final survivor is unique;
the empty-family default is irrelevant to the mechanism.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–272 (descending procedure). The finite-event execution and its minimum-cost certificate are proved here. -/
noncomputable def purchase (F : Finset (Finset E)) : List E → Finset E
  | [] => if h : F.Nonempty then h.choose else ∅
  | x :: xs => purchase (withdraw F x) xs

/-- **Price at the first mandatory appearance of a purchased edge.**
For a nonempty family and a complete descending list of finite reported dropouts, start at a
finite cap and pay an edge the current price when all surviving completions first require it.
Otherwise process the next withdrawal, use that edge's reported dropout price as the new clock
price, and repeat. On an incomplete list the fallback is the last clock price. This quote is used
only for purchased edges; a nonwinner receives zero. Initially indispensable edges receive the cap
before any withdrawal.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, p. 271 and Figure 15.4, p. 272. The opening bridge check, serial ties and first-forcing-price identity are proved here. -/
noncomputable def quote (c : E → ℝ) (e : E) (F : Finset (Finset E)) (P : ℝ) : List E → ℝ
  | [] => P
  | x :: xs => if ∀ B ∈ F, e ∈ B then P else quote c e (withdraw F x) (c x) xs

private lemma subset (F : Finset (Finset E)) (x : E) : withdraw F x ⊆ F := by
  unfold withdraw; split_ifs; exacts [filter_subset .., Subset.rfl]

private lemma nonempty {F : Finset (Finset E)} (ne : F.Nonempty) (x : E) :
    (withdraw F x).Nonempty := by
  unfold withdraw; split_ifs <;> assumption

private lemma uniform (F : Finset (Finset E)) (x : E) (A B : Finset E)
    (ha : A ∈ withdraw F x) (hb : B ∈ withdraw F x) : x ∈ A ↔ x ∈ B := by
  unfold withdraw at *; split_ifs at * with h
  · simp_all
  · have all (T : Finset E) (ht : T ∈ F) : x ∈ T := by
      by_contra nx; exact h ⟨T, mem_filter.mpr ⟨ht, nx⟩⟩
    exact iff_of_true (all A ha) (all B hb)

private lemma closed {F : Finset (Finset E)} (ex : Exchange F) (x : E) :
    Exchange (withdraw F x) := by
  intro A ha B hb z hz nz
  obtain ⟨y, hy, ny, h⟩ := ex A (subset F x ha) B (subset F x hb) z hz nz
  refine ⟨y, hy, ny, ?_⟩; unfold withdraw at *; split_ifs at * with ne
  · apply mem_filter.mpr; refine ⟨h, ?_⟩
    have na := (mem_filter.mp ha).2; have nb := (mem_filter.mp hb).2
    simp [na, show x ≠ y from fun eq => nb (eq ▸ hy)]
  · exact h

private abbrev Covers (F : Finset (Finset E)) (xs : List E) :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ y ∈ B, y ∉ A → y ∈ xs

private lemma tail_cover {F : Finset (Finset E)} {x : E} {xs : List E} (cov : Covers F (x :: xs)) :
    Covers (withdraw F x) xs := by
  intro A ha B hb y hy ny
  have m := cov A (subset F x ha) B (subset F x hb) y hy ny
  rcases List.mem_cons.mp m with eq | h
  · subst y; exact (ny ((uniform F x A B ha hb).mpr hy)).elim
  · exact h

private abbrev cost (c : E → ℝ) (A : Finset E) := ∑ y ∈ A, c y

private lemma swap_cost (c : E → ℝ) {A : Finset E} {x y : E} (hx : x ∈ A) (hy : y ∉ A) :
    cost c (insert y (A.erase x)) = cost c A - c x + c y := by
  unfold cost; rw [sum_insert (by simp [hy])]; linarith [sum_erase_add _ c hx]

private lemma retain {F : Finset (Finset E)} {c : E → ℝ} {x : E} {xs : List E}
    (ex : Exchange F) (cov : Covers F (x :: xs)) (desc : ∀ y ∈ xs, c y ≤ c x)
    {A B : Finset E} (ha : A ∈ F) (hb : B ∈ withdraw F x) :
    ∃ D ∈ withdraw F x, cost c D ≤ cost c A ∧ D ⊆ A ∪ B := by
  by_cases h : (F.filter fun t => x ∉ t).Nonempty
  · have step : withdraw F x = F.filter (fun t => x ∉ t) := ite_eq_left h
    by_cases hx : x ∈ A
    · have nb := (mem_filter.mp (step ▸ hb)).2
      obtain ⟨y, hy, ny, hnew⟩ := ex A ha B (subset _ _ hb) x hx nb
      have dy : y ∈ xs := (List.mem_cons.mp (cov A ha B (subset _ _ hb) y hy ny)).resolve_left
        (fun eq => ny (eq ▸ hx))
      refine ⟨insert y (A.erase x), ?_, ?_, ?_⟩
      · rw [step]; apply mem_filter.mpr
        exact ⟨hnew, by simp [show x ≠ y from fun eq => nb (eq ▸ hy)]⟩
      · rw [swap_cost c hx ny]; linarith [desc y dy]
      · intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_union_right _ hy
        · exact mem_union_left _ (mem_of_mem_erase hz)
    · exact ⟨A, step ▸ mem_filter.mpr ⟨ha, hx⟩, le_rfl, subset_union_left⟩
  · exact ⟨A, by simpa [withdraw, h] using ha, le_rfl, subset_union_left⟩

omit [DecidableEq E] in
private lemma terminal {F : Finset (Finset E)} (cov : Covers F []) {A B : Finset E}
    (ha : A ∈ F) (hb : B ∈ F) : A = B := by
  apply Subset.antisymm <;> intro y hy <;> by_contra ny
  · exact List.not_mem_nil (cov B hb A ha y hy ny)
  · exact List.not_mem_nil (cov A ha B hb y hy ny)

private lemma optimal {F : Finset (Finset E)} {c : E → ℝ} {xs : List E} (ne : F.Nonempty)
    (ex : Exchange F) (cov : Covers F xs) (ord : xs.Pairwise (fun x y => c y ≤ c x)) :
    purchase F xs ∈ F ∧ ∀ A ∈ F, cost c (purchase F xs) ≤ cost c A := by
  induction xs generalizing F with
  | nil =>
    have h : purchase F [] ∈ F := by simpa [purchase, ne] using ne.choose_spec
    exact ⟨h, fun A ha => le_of_eq (congrArg (cost c) (terminal cov h ha))⟩
  | cons x xs ih =>
    have ord' := List.pairwise_cons.mp ord
    have best := ih (nonempty ne x) (closed ex x) (tail_cover cov) ord'.2
    refine ⟨subset _ _ best.1, fun A ha => ?_⟩
    obtain ⟨D, hd, le, _⟩ := retain ex cov ord'.1 ha best.1; exact (best.2 D hd).trans le

private abbrev Alt (c : E → ℝ) (F : Finset (Finset E)) (e : E) :=
  {r : ℝ | ∃ A ∈ F, e ∉ A ∧ r = cost c A}

private lemma pay_forced (c : E → ℝ) {F : Finset (Finset E)} {e : E} (P : ℝ) (xs : List E)
    (h : ∀ A ∈ F, e ∈ A) : quote c e F P xs = P := by
  cases xs with
  | nil => rfl
  | cons x xs => rw [quote, ite_eq_left h]

private lemma price {c : E → ℝ} {e : E} {F : Finset (Finset E)} {xs : List E}
    (ne : F.Nonempty) (ex : Exchange F) (cov : Covers F xs)
    (ord : xs.Pairwise (fun x y => c y ≤ c x)) (P : ℝ) (win : e ∈ purchase F xs)
    (alt : ∃ A ∈ F, e ∉ A) :
    IsLeast (Alt c F e) (cost c (purchase F xs) - c e + quote c e F P xs) := by
  induction xs generalizing F P with
  | nil =>
    obtain ⟨A, ha, na⟩ := alt; exact (na (terminal cov (optimal ne ex cov ord).1 ha ▸ win)).elim
  | cons x xs ih =>
    let D := withdraw F x
    let W := purchase D xs
    have mem : W ∈ D := (optimal (nonempty ne x) (closed ex x) (tail_cover cov)
      (List.pairwise_cons.mp ord).2).1
    change e ∈ W at win
    have nf : ¬∀ A ∈ F, e ∈ A := by obtain ⟨A, h, nh⟩ := alt; exact fun all => nh (all A h)
    rw [quote, ite_eq_right nf]; change IsLeast _ (cost c W - c e + quote c e D (c x) xs)
    have desc := List.pairwise_cons.mp ord
    by_cases still : ∃ B ∈ D, e ∉ B
    · have ind := ih (nonempty ne x) (closed ex x) (tail_cover cov) desc.2 (c x) win still
      obtain ⟨A, ha, na, val⟩ := ind.1
      refine ⟨⟨A, subset _ _ ha, na, val⟩, ?_⟩; rintro _ ⟨T, ht, nt, rfl⟩
      obtain ⟨B, hb, nb⟩ := still
      obtain ⟨U, hu, le, sub⟩ := retain ex cov desc.1 ht hb
      have nu : e ∉ U := fun m => (mem_union.mp (sub m)).elim nt nb
      exact (ind.2 ⟨U, hu, nu, rfl⟩).trans le
    · have forced (B) (hb : B ∈ D) : e ∈ B := by by_contra h; exact still ⟨B, hb, h⟩
      rw [pay_forced _ _ _ forced]
      have changed : (F.filter (fun A => x ∉ A)).Nonempty := by
        by_contra h; have eq : D = F := ite_eq_right h; exact still (eq ▸ alt)
      have step : D = F.filter (fun A => x ∉ A) := ite_eq_left changed
      have mw : W ∈ F.filter (fun A => x ∉ A) := step ▸ mem
      have wx : x ∉ W := (mem_filter.mp mw).2
      have ew : e ≠ x := fun eq => wx (eq ▸ win)
      obtain ⟨A, ha, na⟩ := alt
      obtain ⟨y, hy, ny, sy⟩ := ex W (subset _ _ mem) A ha e win na
      have yx : y = x := by
        by_contra no; have ht : insert y (W.erase e) ∈ D := step ▸ mem_filter.mpr
            ⟨sy, by simp [Ne.symm no, wx]⟩
        have he := forced _ ht; simp [show e ≠ y from fun eq => na (eq ▸ hy)] at he
      subst y
      refine ⟨⟨_, sy, by simp [ew], (swap_cost c win ny).symm⟩, ?_⟩
      rintro _ ⟨B, hb, nb, rfl⟩
      have bx : x ∈ B := by by_contra no; exact nb (forced B (step ▸ mem_filter.mpr ⟨hb, no⟩))
      obtain ⟨z, hz, nz, sz⟩ := ex B hb W (subset _ _ mem) x bx wx
      have ze : z = e := by
        have mem' : insert z (B.erase x) ∈ D := step ▸ mem_filter.mpr
          ⟨sz, by simp [show x ≠ z from fun eq => wx (eq ▸ hz)]⟩
        have he := forced _ mem'; simp [nb] at he; exact he.symm
      subst z
      have le := (optimal (nonempty ne x) (closed ex x) (tail_cover cov) desc.2).2 _
        (show insert e (B.erase x) ∈ D from step ▸ mem_filter.mpr ⟨sz, by simp [ew.symm]⟩)
      rw [swap_cost c bx nz] at le; change cost c W ≤ _ at le; linarith

/-- **Dropout certificates for minimum procurement cost and first-forcing prices.**
Start with a nonempty finite basis-exchange family and a withdrawal order listing every
available edge by weakly decreasing report. Its surviving purchase minimizes total reported
cost among all starting completions. An initially compulsory winner is bought at the cap.
For every other winner $e$, the minimum cost of avoiding $e$ equals the other winning edges'
cost plus the price at the event that forced $e$. The other winning edges' cost is itself
the minimum other-edge cost of a completion required to contain $e$. Equal-price events may
use any serial order; the identities use the resulting winning basis.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–272 (minimum tree, deletion and contraction, bridge cap and clock), and Exercise 15.4, p. 285. The stronger finite basis-family theorem and serial-event optimality and payment certificates are proved here. -/
theorem dropout_certificate (F : Finset (Finset E)) (c : E → ℝ) (P : ℝ) (xs : List E)
    (ne : F.Nonempty) (ex : Exchange F) (all : ∀ A ∈ F, ∀ x ∈ A, x ∈ xs)
    (ord : xs.Pairwise fun x y => c y ≤ c x) : let W := purchase F xs
    W ∈ F ∧ (∀ A ∈ F, ∑ y ∈ W, c y ≤ ∑ y ∈ A, c y) ∧ ∀ e ∈ W,
      (IsLeast {r : ℝ | ∃ B ∈ F, e ∈ B ∧ r = ∑ y ∈ B.erase e, c y} (∑ y ∈ W.erase e, c y)) ∧
      ((∀ B ∈ F, e ∈ B) → quote c e F P xs = P) ∧
      ((∃ B ∈ F, e ∉ B) → IsLeast {r : ℝ | ∃ B ∈ F, e ∉ B ∧ r = ∑ y ∈ B, c y}
        ((∑ y ∈ W.erase e, c y) + quote c e F P xs)) := by
  intro W; have cov : Covers F xs := fun _ _ B hb y hy _ => all B hb y hy
  obtain ⟨mem, opt⟩ := optimal ne ex cov ord
  refine ⟨mem, opt, fun e he => ⟨⟨⟨W, mem, he, rfl⟩, ?_⟩, pay_forced _ _ _, ?_⟩⟩
  · rintro _ ⟨B, hb, eb, rfl⟩; have le := opt B hb
    dsimp only [cost] at le; linarith [sum_erase_add W c he, sum_erase_add B c eb]
  · intro alt; have cert := price ne ex cov ord P he alt
    have eq : cost c W - c e = ∑ y ∈ W.erase e, c y := by
      unfold cost; linarith [sum_erase_add W c he]
    change IsLeast _ (cost c W - c e + _) at cert; rwa [eq] at cert

/-- **A replaceable winner is paid at another edge's effective dropout.**
For a finite nonempty basis-exchange family with every edge processed in descending order,
fix a winner that was not compulsory at the opening. There is an actual withdrawal event of
a distinct edge such that, just before this event, a surviving completion avoids the winner,
just afterwards every completion needs the winner and avoids the withdrawn edge, and the
winner's payment is this withdrawal price. Equal-price steps need not be combined.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2 and Figure 15.4, pp. 271–272 (newly compulsory purchases), and Exercise 15.4, p. 285. The prefix witness, distinct dropout and identity of the recorded price are proved here. -/
theorem forcing_event (F : Finset (Finset E)) (c : E → ℝ) (C : ℝ) (xs : List E) (e : E)
    (ne : F.Nonempty) (ex : Exchange F) (all : ∀ A ∈ F, ∀ a ∈ A, a ∈ xs)
    (ord : xs.Pairwise fun a b => c b ≤ c a) (win : e ∈ purchase F xs) (alt : ∃ A ∈ F, e ∉ A) :
    ∃ pre x post, xs = pre ++ x :: post ∧ x ≠ e ∧ quote c e F C xs = c x ∧
      (∃ A ∈ pre.foldl withdraw F, e ∉ A) ∧
      ∀ A ∈ withdraw (pre.foldl withdraw F) x, e ∈ A ∧ x ∉ A := by
  have cov : Covers F xs := fun _ _ A ha a m _ => all A ha a m
  clear all
  induction xs generalizing F C with
  | nil =>
    obtain ⟨A, ha, na⟩ := alt; exact (na (terminal cov (optimal ne ex cov ord).1 ha ▸ win)).elim
  | cons y ys ih =>
    let D := withdraw F y
    have ord' := (List.pairwise_cons.mp ord).2
    have mem : purchase D ys ∈ D := (optimal (nonempty ne y) (closed ex y) (tail_cover cov) ord').1
    have nf : ¬ ∀ A ∈ F, e ∈ A := by obtain ⟨A, ha, no⟩ := alt; exact fun h => no (h A ha)
    by_cases still : ∃ B ∈ D, e ∉ B
    · obtain ⟨pre, x, post, eq, dx, pay, before, after⟩ := ih _ _ (nonempty ne y) (closed ex y)
        ord' win still (tail_cover cov)
      refine ⟨y :: pre, x, post, congrArg (y :: ·) eq, dx, ?_, before, after⟩
      rw [quote, ite_eq_right nf]; exact pay
    · have forced (A) (ha : A ∈ D) : e ∈ A := by by_contra no; exact still ⟨A, ha, no⟩
      have hd : (F.filter fun A => y ∉ A).Nonempty := by
        by_contra h; have eq : D = F := ite_eq_right h; exact still (eq ▸ alt)
      have dy (A) (ha : A ∈ D) : y ∉ A := by
        change A ∈ withdraw F y at ha; rw [withdraw, ite_eq_left hd] at ha
        exact (mem_filter.mp ha).2
      refine ⟨[], y, ys, rfl, fun eq => dy _ mem (eq ▸ win), ?_, alt,
        fun A h => ⟨forced A h, dy A h⟩⟩
      rw [quote, ite_eq_right nf]; exact pay_forced c _ _ forced

/-- **Every clock transfer is a bounded opening or withdrawal price.**
Assume a nonempty exchange family and a complete descending withdrawal schedule, with all
prices nonnegative and at most the opening cap. A purchased edge is paid the opening cap if
it was already necessary, and otherwise is paid
one of the listed rival dropout prices. The transfer lies in the clock interval
and covers the winner’s report. Equal costs can give zero surplus; winning at equality is
not guaranteed under every priority rule.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, p. 271 (cost interval and upper bound on transfers), and Exercise 15.4, p. 285. The bounds for winners and first-event origin of the price in the serial mechanism are proved here. -/
theorem transfer_bounds (F : Finset (Finset E)) (ne : F.Nonempty) (ex : Exchange F)
    (c : E → ℝ) (C : ℝ) (xs : List E) (all : ∀ A ∈ F, ∀ a ∈ A, a ∈ xs)
    (ord : xs.Pairwise fun a b => c b ≤ c a) (bounds : ∀ x ∈ xs, 0 ≤ c x ∧ c x ≤ C)
    (e : E) (win : e ∈ purchase F xs) :
    0 ≤ quote c e F C xs ∧ c e ≤ quote c e F C xs ∧ quote c e F C xs ≤ C ∧
      (quote c e F C xs = C ∨ ∃ x ∈ xs, x ≠ e ∧ c x = quote c e F C xs) := by
  have cert := dropout_certificate F c C xs ne ex all ord
  have range := bounds e (all _ cert.1 e win)
  by_cases forced : ∀ A ∈ F, e ∈ A
  · rw [pay_forced c C xs forced]; exact ⟨range.1.trans range.2, range.2, le_rfl, Or.inl rfl⟩
  · push Not at forced
    obtain ⟨pre, x, post, eq, dif, pay, _, _⟩ := forcing_event F c C xs e ne ex all ord win forced
    have mx : x ∈ xs := by rw [eq]; simp
    obtain ⟨B, hb, _, val⟩ := ((cert.2.2 e win).2.2 forced).1
    have le := cert.2.1 B hb; have decomp := sum_erase_add (purchase F xs) c win
    exact ⟨pay ▸ (bounds x mx).1, by linarith, pay ▸ (bounds x mx).2, Or.inr ⟨x, mx, dif, pay.symm⟩⟩

/-- **Fixed-cost utility of a procurement bidder at the clock outcome.**
For a nonempty family and a complete descending list of finite reported dropouts, a purchased edge
receives the price of its first forced completion and incurs its true cost, not its announced
dropout price. An edge not purchased receives no transfer and incurs no cost. The opening cap is
common across all deviations.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–271 (edge costs and procurement transfers), and Exercise 15.4, p. 285. The clock execution on fixed reports and its unilateral comparisons are proved here. -/
noncomputable def utility (F : Finset (Finset E)) (C : ℝ) (c : E → ℝ) (xs : List E)
    (e : E) (v : ℝ) := if e ∈ purchase F xs then quote c e F C xs - v else 0

private lemma payoff {F : Finset (Finset E)} {c d : E → ℝ} {C : ℝ} {e : E} {xs : List E}
    (ne : F.Nonempty) (ex : Exchange F) (all : ∀ A ∈ F, ∀ x ∈ A, x ∈ xs)
    (ord : xs.Pairwise fun x y => d y ≤ d x) (same : ∀ y, y ≠ e → d y = c y) {r : ℝ}
    (minAlt : IsLeast (Alt c F e) r) :
    utility F C d xs e (c e) = r - cost c (purchase F xs) := by
  let W := purchase F xs
  obtain ⟨mem, opt, piv⟩ := dropout_certificate F d C xs ne ex all ord
  have except (A : Finset E) : cost d (A.erase e) = cost c (A.erase e) :=
    sum_congr rfl (fun y h => same y (ne_of_mem_erase h))
  have nocost (A : Finset E) (absent : e ∉ A) : cost d A = cost c A := by
    simpa only [erase_eq_of_notMem absent] using except A
  have equal : Alt d F e = Alt c F e := by
    ext z; constructor
    · rintro ⟨A, ha, na, eq⟩; exact ⟨A, ha, na, eq.trans (nocost A na)⟩
    · rintro ⟨A, ha, na, eq⟩; exact ⟨A, ha, na, eq.trans (nocost A na).symm⟩
  have minD : IsLeast (Alt d F e) r := equal ▸ minAlt
  by_cases win : e ∈ W
  · obtain ⟨A, ha, na, _⟩ := minAlt.1
    have val := minD.unique ((piv e win).2.2 ⟨A, ha, na⟩)
    change r = cost d (W.erase e) + quote d e F C xs at val; rw [except] at val
    change (if e ∈ W then _ else _) = r - cost c W; rw [ite_eq_left win]
    unfold cost at *; linarith [sum_erase_add W c win]
  · have best : IsLeast (Alt d F e) (cost d W) := by
      refine ⟨⟨W, mem, win, rfl⟩, ?_⟩; rintro _ ⟨A, ha, _, rfl⟩; exact opt A ha
    have eq := minD.unique best; rw [nocost W win] at eq
    change (if e ∈ W then _ else _) = r - cost c W; rw [ite_eq_right win, eq, sub_self]

/-- **The critical procurement report is an upper cutoff, not a minimum winning bid.**
Fix a replaceable edge, other reported costs, and a nonempty exchange family. Let $d$ be
the attained minimum cost without the edge, and $k$ the attained minimum other-edge cost when
requiring it. After any replacement report $x$, the descending clock buys the edge if
$x<d-k$ and rejects it if $x>d-k$. At equality the outcome can depend on priority, but any
winner receives $d-k$ and not its own bid in general. No restricted minimum is taken over
an empty set: compulsory edges are instead handled by the opening-cap convention.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, p. 271 (deletion-minus-contraction formula), and Exercise 15.4, p. 285. The direction of the bid cutoff, both strict implications and tie-price identity for the serial implementation are proved here. -/
theorem critical_report (F : Finset (Finset E)) (ne : F.Nonempty) (ex : Exchange F)
    (C : ℝ) (c : E → ℝ) (e : E) {d k : ℝ}
    (hd : IsLeast {r : ℝ | ∃ A ∈ F, e ∉ A ∧ r = ∑ y ∈ A, c y} d)
    (hk : IsLeast {r : ℝ | ∃ A ∈ F, e ∈ A ∧ r = ∑ y ∈ A.erase e, c y} k)
    (x : ℝ) (xs : List E) (all : ∀ A ∈ F, ∀ a ∈ A, a ∈ xs)
    (ord : xs.Pairwise fun a b => update c e x b ≤ update c e x a) : let W := purchase F xs
    (x < d - k → e ∈ W) ∧ (d - k < x → e ∉ W) ∧
      (e ∈ W → quote (update c e x) e F C xs = d - k) := by
  intro W; let b := update c e x
  have exc (A : Finset E) : cost b (A.erase e) = cost c (A.erase e) :=
    sum_congr rfl (fun y h => update_of_ne (ne_of_mem_erase h) _ _)
  have same (A : Finset E) (h : e ∉ A) : cost b A = cost c A := by
    simpa only [erase_eq_of_notMem h] using exc A
  have plus (A : Finset E) (h : e ∈ A) : cost b A = cost c (A.erase e) + x := by
    rw [← exc]; exact (show cost b (A.erase e) + b e = cost b A from sum_erase_add _ _ h).symm.trans
      (by rw [show b e = x from update_self ..])
  obtain ⟨B, hb, nb, bv⟩ := hd.1; obtain ⟨K, hK, ek, kv⟩ := hk.1
  change d = cost c B at bv; change k = cost c (K.erase e) at kv
  obtain ⟨mem, opt, piv⟩ := dropout_certificate F b C xs ne ex all ord
  change W ∈ F at mem
  change ∀ A ∈ F, cost b W ≤ cost b A at opt
  have including (h : e ∈ W) : cost c (W.erase e) = k := by
    have le := opt K hK; rw [plus W h, plus K ek, ← kv] at le
    exact le_antisymm (le_of_add_le_add_right le) (hk.2 ⟨W, mem, h, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro lt; by_contra lose; have le := opt K hK; rw [same W lose, plus K ek, ← kv] at le
    linarith [show d ≤ cost c W from hd.2 ⟨W, mem, lose, rfl⟩]
  · intro lt h; have le := opt B hb; rw [plus W h, including h, same B nb, ← bv] at le; linarith
  · intro win
    have alt : IsLeast (Alt b F e) d := by
      refine ⟨⟨B, hb, nb, bv.trans (same B nb).symm⟩, ?_⟩
      rintro _ ⟨A, ha, na, rfl⟩; rw [same A na]; exact hd.2 ⟨A, ha, na, rfl⟩
    have eq := alt.unique ((piv e win).2.2 ⟨B, hb, nb⟩)
    change d = cost b (W.erase e) + quote b e F C xs at eq; rw [exc, including win] at eq
    change quote b e F C xs = _; linarith

/-- **Truthful dropout at cost is weakly dominant against fixed rival dropouts.**
For a nonempty finite basis-exchange family, fix every rival's dropout price. Replacing an
edge's true-cost dropout by any other report, and processing the resulting new order of
withdrawals, cannot increase its utility. Tied reports may be serialized differently on the
two runs. Truthful utility is nonnegative when the true cost is at most the opening cap.
A compulsory edge receives the same cap on both runs; no infinite counterfactual is used.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–271 and Exercise 15.4, p. 285 (incentive question for descending procurement). The exact serial-event comparison for every unilateral dropout report and the compulsory-edge boundary are proved here; no claim about signals or contingent rival strategies is required. -/
theorem dropout_incentives (F : Finset (Finset E)) (ne : F.Nonempty) (ex : Exchange F)
    (C : ℝ) (c : E → ℝ) (e : E) (x : ℝ) (xs ys : List E) (cap : c e ≤ C)
    (ax : ∀ A ∈ F, ∀ z ∈ A, z ∈ xs) (ay : ∀ A ∈ F, ∀ z ∈ A, z ∈ ys)
    (ox : xs.Pairwise fun a b => c b ≤ c a)
    (oy : ys.Pairwise fun a b => update c e x b ≤ update c e x a) :
    0 ≤ utility F C c xs e (c e) ∧
      utility F C (update c e x) ys e (c e) ≤ utility F C c xs e (c e) := by
  have orig := dropout_certificate F c C xs ne ex ax ox
  have devi := dropout_certificate F (update c e x) C ys ne ex ay oy
  by_cases forced : ∀ B ∈ F, e ∈ B
  · simp [utility, forced _ orig.1, forced _ devi.1, pay_forced _ _ _ forced, cap]
  · push Not at forced; obtain ⟨B, hb, nb⟩ := forced
    let D := F.filter fun A => e ∉ A
    have non : D.Nonempty := ⟨B, mem_filter.mpr ⟨hb, nb⟩⟩
    obtain ⟨T, ht, best⟩ := D.exists_min_image (cost c) non
    have alt : IsLeast (Alt c F e) (cost c T) := by
      refine ⟨⟨T, (mem_filter.mp ht).1, (mem_filter.mp ht).2, rfl⟩, ?_⟩
      rintro _ ⟨A, ha, na, rfl⟩; exact best A (mem_filter.mpr ⟨ha, na⟩)
    rw [payoff ne ex ax ox (fun _ _ => rfl) alt,
      payoff ne ex ay oy (fun j h => update_of_ne h x c) alt]
    exact ⟨sub_nonneg.mpr (orig.2.1 _ (mem_filter.mp ht).1), sub_le_sub_left (orig.2.1 _ devi.1) _⟩

/-- **Realized owner utility along a no-own-withdrawal history.**
Fix one owner, its cost and the rival events that would occur while this owner stays. An
outstanding owner can quit before the next event, or stay and let the rival withdraw at the
next price. A newly compulsory edge is bought immediately; if still optional at the end it
gets no payment. A continuation rule may depend on all prices and edge labels observed so
far, encoded by the list of past events in newest-first order. It may not change rival events
before its own first withdrawal. Once it quits while optional it cannot be purchased later.
The definition accepts any family and any events. On the empty family the forcing test holds
vacuously, so the owner is credited $P-v$ at once although nothing can be bought; an event
naming the owner's own edge is processed by `withdraw` like any other and may delete the
owner's completions. The clock reading above presumes a nonempty family and events naming
only rival edges.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 271–272, and Exercise 15.4, p. 285 (remaining active on a descending clock). This finite event-history model and its stopping comparison are proved here. -/
noncomputable def stoppingUtility (e : E) (v : ℝ) (stay : List (ℝ × E) → ℝ → Bool)
    (past : List (ℝ × E)) (F : Finset (Finset E)) (P : ℝ) : List (ℝ × E) → ℝ
  | [] => if ∀ A ∈ F, e ∈ A then P - v else 0
  | z :: zs => if ∀ A ∈ F, e ∈ A then P - v else if stay past z.1 then
      stoppingUtility e v stay (z :: past) (withdraw F z.2) z.1 zs else 0

/-- **Cost-cutoff stopping beats every unilateral history-dependent exit.**
Consider the finite rival withdrawal history while an edge remains active, with nonincreasing
asking prices from the opening cap. The owner weakly maximizes its realized utility by staying
at each price at least its own cost. This holds against every exit decision based on past
events, even if quitting between two events is allowed: before the next compulsory purchase
an optional edge that quits earns zero. At a price equal to cost, buying yields zero utility.
After any such optional withdrawal, no subsequent responses can restore that edge to a
surviving completion. Both statements are proved for every family and event list, including
the empty family and events naming the owner's own edge, on which `stoppingUtility` is
defined as documented there; they describe the clock only for a nonempty family and events
naming rival edges.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.4, p. 285, with the serial event convention for §15.4.2, p. 271. Optimal stopping along each finite no-own-exit history and irreversible elimination on exit are proved here. -/
theorem optimal_stopping (e : E) (v : ℝ) (zs : List (ℝ × E))
    (F : Finset (Finset E)) (C : ℝ) (vc : v ≤ C) (cap : ∀ z ∈ zs, z.1 ≤ C)
    (ord : zs.Pairwise fun x y => y.1 ≤ x.1) :
    (∀ stay, stoppingUtility e v stay [] F C zs ≤
      stoppingUtility e v (fun _ p => decide (v ≤ p)) [] F C zs) ∧
    ((∃ A ∈ F, e ∉ A) → ∀ future : List E, ∀ B ∈ future.foldl withdraw (withdraw F e), e ∉ B) := by
  have below (events : List (ℝ × E)) (p : ℝ) (h : p ≤ v) (future : ∀ z ∈ events, z.1 ≤ v)
      (S : Finset (Finset E)) (past : List (ℝ × E)) (g : List (ℝ × E) → ℝ → Bool) :
      stoppingUtility e v g past S p events ≤ 0 := by
    induction events generalizing p S past with
    | nil => simp only [stoppingUtility]; split_ifs <;> linarith
    | cons z zs ih =>
      rw [stoppingUtility]; split_ifs
      · linarith
      · exact ih z.1 (future z (by simp))
          (fun a ha => future a (List.mem_cons_of_mem _ ha)) _ _
      · exact le_rfl
  have response (events : List (ℝ × E)) (p : ℝ) (h : v ≤ p) (future : ∀ z ∈ events, z.1 ≤ p)
      (sorted : events.Pairwise fun x y => y.1 ≤ x.1) (S : Finset (Finset E))
      (past : List (ℝ × E)) (g : List (ℝ × E) → ℝ → Bool) :
      let truth := stoppingUtility e v (fun _ q => decide (v ≤ q)) past S p events
      0 ≤ truth ∧ stoppingUtility e v g past S p events ≤ truth := by
    induction events generalizing p S past with
    | nil => dsimp only [stoppingUtility]; split_ifs <;> constructor <;> linarith
    | cons z zs ih =>
      dsimp only [stoppingUtility]
      by_cases force : ∀ A ∈ S, e ∈ A
      · simp only [ite_eq_left force]; exact ⟨sub_nonneg.mpr h, le_rfl⟩
      · simp only [ite_eq_right force, decide_eq_true_eq]
        obtain ⟨des, rest⟩ := List.pairwise_cons.mp sorted
        by_cases good : v ≤ z.1
        · rw [ite_eq_left good]; have hr := ih z.1 good des rest (withdraw S z.2) (z :: past)
          refine ⟨hr.1, ?_⟩; split_ifs <;> first | exact hr.1 | exact hr.2
        · rw [ite_eq_right good]; refine ⟨le_rfl, ?_⟩; split_ifs
          · have low := le_of_not_ge good
            exact below zs z.1 low (fun y hy => (des y hy).trans low) _ _ g
          · exact le_rfl
  refine ⟨fun stay => (response zs C vc cap ord F [] stay).2, ?_⟩
  rintro ⟨A, ha, no⟩ xs
  have sub (l : List E) (S : Finset (Finset E)) : l.foldl withdraw S ⊆ S := by
    induction l generalizing S with
    | nil => exact Subset.rfl
    | cons x l ih => exact (ih _).trans (subset S x)
  intro B hb; have avail : (F.filter fun A => e ∉ A).Nonempty := ⟨A, mem_filter.mpr ⟨ha, no⟩⟩
  have mem := sub xs (withdraw F e) hb; rw [withdraw, ite_eq_left avail] at mem
  exact (mem_filter.mp mem).2

open SimpleGraph GraphicMatroid

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Spanning-tree completions of a finite connected graph.**
Keep each undirected edge's identity and represent each candidate tree by its finite edge
set. The family consists of the bases of the graph's forest matroid: for a connected graph
these are precisely its spanning trees, not arbitrary connected edge sets. For a disconnected
graph they are its maximal spanning forests.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–271 (spanning trees as feasible purchases). The graphic-basis representation and its equivalence to spanning trees are proved here. -/
noncomputable def trees (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical
  exact univ.filter (fun B : Finset (Sym2 V) => (graphicMatroid G).IsBase (B : Set (Sym2 V)))

omit [DecidableEq V] in
private lemma tree_mem (G : SimpleGraph V) (B : Finset (Sym2 V)) : B ∈ trees G ↔
    (graphicMatroid G).IsBase (B : Set (Sym2 V)) := by classical simp [trees]

omit [Fintype V] [DecidableEq V] in
private lemma edges_exact {G : SimpleGraph V} {S : Set (Sym2 V)} (h : S ⊆ G.edgeSet) :
    (fromEdgeSet S).edgeSet = S := by
  rw [edgeSet_fromEdgeSet]; ext e
  exact ⟨And.left, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (h he)⟩⟩

omit [DecidableEq V] in
private lemma spanning {G : SimpleGraph V} (hg : G.Connected) (B : Finset (Sym2 V)) :
    B ∈ trees G ↔ (B : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (B : Set (Sym2 V))).IsTree := by
  rw [tree_mem, Matroid.isBase_iff_maximal_indep]; constructor
  · intro hm; obtain ⟨sub, forest⟩ := graphicMatroid_indep.mp hm.prop
    have le : fromEdgeSet (B : Set (Sym2 V)) ≤ G := (G.fromEdgeSet_le).mpr (fun _ h => sub h.1)
    refine ⟨sub, (hg.maximal_le_isAcyclic_iff_isTree le).mp ⟨⟨le, forest⟩, ?_⟩⟩
    intro T hT gt; apply edgeSet_subset_edgeSet.mp; rw [edges_exact sub]
    apply hm.le_of_ge (y := T.edgeSet)
    · apply graphicMatroid_indep.mpr; exact ⟨edgeSet_mono hT.1, by simpa using hT.2⟩
    · simpa [edges_exact sub] using edgeSet_mono gt
  · rintro ⟨sub, tr⟩
    have hle : fromEdgeSet (B : Set (Sym2 V)) ≤ G := (G.fromEdgeSet_le).mpr (fun _ h => sub h.1)
    have hmax := (hg.maximal_le_isAcyclic_iff_isTree hle).mpr tr
    refine ⟨graphicMatroid_indep.mpr ⟨sub, tr.isAcyclic⟩, ?_⟩; intro T hi ge
    obtain ⟨ts, ta⟩ := graphicMatroid_indep.mp hi
    have rev := hmax.le_of_ge (y := fromEdgeSet T)
      ⟨G.fromEdgeSet_le.mpr (fun _ h => ts h.1), ta⟩ (fromEdgeSet_mono ge)
    simpa [edges_exact ts, edges_exact sub] using edgeSet_mono rev

private lemma tree_exchange (G : SimpleGraph V) : Exchange (trees G) := by
  intro A ha B hb x hx nx
  obtain ⟨y, ⟨hy, ny⟩, new⟩ := ((tree_mem G _).mp ha).exchange_mem ((tree_mem G _).mp hb) hx nx
  exact ⟨y, hy, ny, (tree_mem G _).mpr (by simpa only [coe_insert, coe_erase] using new)⟩

omit [DecidableEq V] in
private lemma tree_nonempty (G : SimpleGraph V) : (trees G).Nonempty := by
  classical
  obtain ⟨B, hb⟩ := (graphicMatroid G).exists_isBase
  exact ⟨B.toFinset, (tree_mem _ _).mpr (by simpa using hb)⟩

omit [DecidableEq V] in
/-- **A compulsory tree edge is exactly a disconnecting deletion.**
In a finite connected simple graph, deleting an edge identity leaves the graph connected
exactly when a spanning-tree completion avoids it. Consequently a nonreplaceable edge must
be bought at the initial cap, not priced by a fictitious finite minimum after deletion.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, p. 271 (cap for a disconnecting deletion). The finite completion certificate for this bridge test is proved here. -/
theorem deletion_connected {G : SimpleGraph V} (hg : G.Connected) (e : Sym2 V) :
    (G.deleteEdges {e}).Connected ↔ ∃ B ∈ trees G, e ∉ B := by
  classical
  constructor
  · intro hd; obtain ⟨T, sub, tr⟩ := hd.exists_isTree_le
    have incl := edgeSet_mono sub; rw [edgeSet_deleteEdges] at incl
    refine ⟨T.edgeSet.toFinset, (spanning hg _).mpr ?_, ?_⟩
    · simp only [Set.coe_toFinset, fromEdgeSet_edgeSet]; exact ⟨fun _ h => (incl h).1, tr⟩
    · simpa using (show e ∉ T.edgeSet from fun m => (incl m).2 rfl)
  · rintro ⟨B, hb, nb⟩; obtain ⟨sub, tr⟩ := (spanning hg _).mp hb
    apply tr.connected.mono; apply edgeSet_subset_edgeSet.mp
    rw [edges_exact sub, edgeSet_deleteEdges]
    intro x hx; exact ⟨sub hx, fun eq => nb ((show x = e from eq) ▸ hx)⟩

/-- **Residual tree completions after each actual graph dropout.**
Beginning with a finite connected undirected graph, test each proposed withdrawal in order.
Erase the edge if the graph stays connected; otherwise leave the previously forced purchase
in place. After every finite prefix the remaining graph is connected, and its spanning trees
are exactly the survivors of the corresponding family updates. Keeping forced edges in every
completion represents buying and contracting them, without collapsing other edge identities.
The identity holds for any event prefix, including several events at the same clock price.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, p. 271 and Figure 15.4, p. 272 (dropout and bridge purchases). The graph-prefix to completion-family identity with serial withdrawals is proved here. -/
theorem residual_completions (G : SimpleGraph V) (hg : G.Connected) (xs : List (Sym2 V)) :
    let step := fun (H : SimpleGraph V) (x : Sym2 V) => open scoped Classical in
      if (H.deleteEdges {x}).Connected then H.deleteEdges {x} else H
    (xs.foldl step G).Connected ∧ xs.foldl withdraw (trees G) = trees (xs.foldl step G) := by
  classical
  intro step
  induction xs generalizing G with
  | nil => exact ⟨hg, rfl⟩
  | cons x xs ih =>
    have valid : (step G x).Connected := by dsimp only [step]; split_ifs <;> assumption
    have eq : withdraw (trees G) x = trees (step G x) := by
      by_cases hd : (G.deleteEdges {x}).Connected
      · obtain ⟨B, hb, nb⟩ := (deletion_connected hg x).mp hd
        have ne : ((trees G).filter (fun T => x ∉ T)).Nonempty := ⟨B, mem_filter.mpr ⟨hb, nb⟩⟩
        dsimp only [step]; rw [ite_eq_left hd, withdraw, ite_eq_left ne]; ext T
        rw [mem_filter, spanning hg, spanning hd, edgeSet_deleteEdges]; constructor
        · rintro ⟨⟨sub, tr⟩, no⟩
          exact ⟨fun y m => ⟨sub m, fun eq => no ((show y = x from eq) ▸ m)⟩, tr⟩
        · rintro ⟨sub, tr⟩; exact ⟨⟨fun _ m => (sub m).1, tr⟩, fun m => (sub m).2 rfl⟩
      · have none : ¬ ((trees G).filter (fun T => x ∉ T)).Nonempty := by
          rintro ⟨T, ht⟩; exact hd ((deletion_connected hg x).mpr ⟨T, (mem_filter.mp ht).1,
            (mem_filter.mp ht).2⟩)
        dsimp only [step]; rw [ite_eq_right hd, withdraw, ite_eq_right none]
    simp only [List.foldl_cons, eq]; exact ih _ valid

/-- **Descending procurement produces an actual minimum spanning tree and pivot receipts.**
For a finite connected simple graph, process all graph edges in weakly decreasing order of
their fixed real cost reports (no bounds on the reports are assumed). At the opening and
after each serial dropout buy every newly compulsory edge. The resulting graph is a spanning
tree of minimum total report. A purchased original bridge receives $C$; otherwise its clock
price is the minimum cost of a tree avoiding it less the minimum cost of the other edges of a
tree containing it. Requiring
the edge and not counting its own cost is the tree-completion form of contraction. A tie
need not give a unique MST. This is a procurement threshold, not a minimum winning report.
Since the reports are unbounded, the cap $C$ is not claimed to bound these quotes;
`transfer_bounds` gives the bounds $c_e\le$ quote $\le C$ when every report lies in $[0,C]$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–272, and Exercise 15.4, p. 285 (clock/MST payment equivalence question). The graph-level theorem for the stated serial convention with explicit alternative optima is proved here. -/
theorem tree_clock {G : SimpleGraph V} (hg : G.Connected) (c : Sym2 V → ℝ) (C : ℝ)
    (xs : List (Sym2 V)) (all : ∀ e ∈ G.edgeSet, e ∈ xs) (ord : xs.Pairwise fun x y => c y ≤ c x) :
    let W := purchase (trees G) xs
    (W : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (W : Set (Sym2 V))).IsTree ∧
    (∀ T : Finset (Sym2 V), (T : Set (Sym2 V)) ⊆ G.edgeSet →
      (fromEdgeSet (T : Set (Sym2 V))).IsTree →
      ∑ y ∈ W, c y ≤ ∑ y ∈ T, c y) ∧ ∀ e ∈ W,
      IsLeast {r : ℝ | ∃ B ∈ trees G, e ∈ B ∧ r = ∑ y ∈ B.erase e, c y} (∑ y ∈ W.erase e, c y) ∧
      ((G.deleteEdges {e}).Connected →
        IsLeast {r : ℝ | ∃ B ∈ trees G, e ∉ B ∧ r = ∑ y ∈ B, c y}
          ((∑ y ∈ W.erase e, c y) + quote c e (trees G) C xs)) ∧
      (¬ (G.deleteEdges {e}).Connected → quote c e (trees G) C xs = C) := by
  classical
  intro W; obtain ⟨mem, opt, piv⟩ := dropout_certificate (trees G) c C xs (tree_nonempty _)
    (tree_exchange G) (fun A h e m => all e ((spanning hg _).mp h |>.1 m)) ord
  obtain ⟨sub, ht⟩ := (spanning hg _).mp mem
  refine ⟨sub, ht, fun T incl tr => opt T ((spanning hg _).mpr ⟨incl, tr⟩), fun e he => ?_⟩
  have p := piv e he; refine ⟨p.1, fun conn => ?_, fun conn => ?_⟩
  · exact p.2.2 ((deletion_connected hg e).mp conn)
  · apply p.2.1; intro T hT; by_contra no; exact conn ((deletion_connected hg e).mpr ⟨T, hT, no⟩)

/-- **Ex post dropout incentives in the tree clock.**
In a finite simple graph, connected or not, the completions are the bases of its forest
matroid: its spanning trees if it is connected, its maximal spanning forests otherwise. Fix a
true cost for one edge, at most the opening cap $C$, and arbitrary real dropout prices for its
rivals; no other bound is assumed. Quitting at the true cost is weakly better than quitting at
any other real price and gives nonnegative utility. Both executions rerank
the actual withdrawal prices, with arbitrary serial choices at ties. Paying the cap to a
compulsory edge is included, and a loser neither incurs its cost nor receives a transfer.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.4.2, pp. 270–272 and Exercise 15.4, p. 285 (dropout incentive question). The fixed-cost graph statement with recalculated event orders and serial ties is proved here; only the true bidder's cap bound is needed in the comparison. -/
theorem tree_incentives (G : SimpleGraph V) (C : ℝ) (c : Sym2 V → ℝ) (e : Sym2 V) (x : ℝ)
    (xs ys : List (Sym2 V)) (cap : c e ≤ C) (ax : ∀ a ∈ G.edgeSet, a ∈ xs)
    (ay : ∀ a ∈ G.edgeSet, a ∈ ys) (ox : xs.Pairwise fun a b => c b ≤ c a)
    (oy : ys.Pairwise fun a b => update c e x b ≤ update c e x a) :
    0 ≤ utility (trees G) C c xs e (c e) ∧
      utility (trees G) C (update c e x) ys e (c e) ≤ utility (trees G) C c xs e (c e) := by
  have incl (A) (ha : A ∈ trees G) : (A : Set (Sym2 V)) ⊆ G.edgeSet :=
    ((tree_mem G _).mp ha).subset_ground
  exact dropout_incentives _ (tree_nonempty G) (tree_exchange G) C c e x xs ys cap
    (fun A ha y hy => ax y (incl A ha hy)) (fun A ha y hy => ay y (incl A ha hy)) ox oy

end Cslib.Algorithms.Lean.TreeProcurement
