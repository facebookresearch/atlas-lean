/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Range
public import MathlibExt.GameTheory.SpragueGrundyValues
import Mathlib.Tactic

/-!
# Nimber zero and nimber one in Max-Welter

**The two lowest normal-play values.**
For a finite set of at least two distinct natural-number coin locations, the two rightmost
locations and the number of coins determine whether the nimber is zero or one. Only the
rightmost coin can move; it may cross other coins en route to a vacant lower index.

Source: N. B. Ho, [*The game Max-Welter*](https://arxiv.org/pdf/1202.4075v6),
arXiv:1202.4075v6 (12 November 2013), §§2–3, Theorems 1–2, pp. 3–4.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MaxWelter

open Finset MetaMathlibExt MetaMathlibExt.SpragueGrundy

private abbrev top (s : Finset ℕ) := s.sup id
private abbrev rest (s : Finset ℕ) := s.erase (top s)
private abbrev pen (s : Finset ℕ) := top (rest s)

private theorem le_top {s : Finset ℕ} {a : ℕ} (h : a ∈ s) : a ≤ top s := le_sup (f := id) h
private theorem top_mem {s : Finset ℕ} (h : s.Nonempty) : top s ∈ s := by
  obtain ⟨a, ha, e⟩ := exists_mem_eq_sup s h id
  change s.sup id ∈ s; rw [e]; exact ha

/-- **Legal replacements of the rightmost coin.**
For any finite starting set $S$ of distinct natural sites, a position $T$ lists its occupied
sites. If its largest site is $m$, a move replaces $m$ by any unoccupied natural $y<m$.
Intervening coins do not block this move. The next player loses if no replacement is legal;
this also defines play on the empty set and on singletons.

Source: N. B. Ho, [*The game Max-Welter*](https://arxiv.org/pdf/1202.4075v6),
arXiv:1202.4075v6 (12 November 2013), §1, for the normal-play rule. -/
abbrev game (S : Finset ℕ) : ImpartialGame where
  Pos := Finset ℕ
  eqDec := inferInstance
  moves T := ((range (T.sup id)) \ T).image fun y => insert y (T.erase (T.sup id))
  start := S
  rank T := ∑ a ∈ T, a
  rank_lt := by
    intro T U h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    obtain ⟨lt, vac⟩ := mem_sdiff.mp hy
    have lt := mem_range.mp lt
    have ht : T.sup id ∈ T := top_mem (by by_contra! he; simp [he] at lt)
    rw [sum_insert (fun hm => vac (mem_of_mem_erase hm))]
    have H := sum_erase_add T (fun a => a) ht
    omega

private abbrev move (s t : Finset ℕ) := t ∈ (game s).moves s
private theorem moves {s t : Finset ℕ} : move s t ↔
    ∃ y < top s, y ∉ s ∧ insert y (rest s) = t := by simp [move, game, and_assoc]

private theorem card_move {s t : Finset ℕ} (hm : move s t) : t.card = s.card := by
  obtain ⟨y, lt, vac, rfl⟩ := moves.mp hm
  rw [card_insert_of_notMem (fun h => vac (mem_of_mem_erase h))]
  exact card_erase_add_one (top_mem (by by_contra! he; simp [he] at lt))

private theorem card_bound (s : Finset ℕ) : s.card ≤ top s + 1 := calc
  s.card ≤ (range (top s + 1)).card :=
    card_le_card fun a ha => mem_range.mpr (by have := le_top ha; omega)
  _ = _ := card_range _

private theorem second_facts {s : Finset ℕ} (hk : 2 ≤ s.card) :
    pen s ∈ rest s ∧ pen s < top s ∧ s.card ≤ pen s + 2 := by
  have ht := top_mem (card_pos.mp (by omega : 0 < s.card))
  have size := card_erase_add_one ht
  have hp : pen s ∈ rest s := top_mem (card_pos.mp (by change 0 < (s.erase (top s)).card; omega))
  have bound : (rest s).card ≤ pen s + 1 := card_bound (rest s)
  exact ⟨hp, lt_of_le_of_ne (le_top (mem_of_mem_erase hp)) (mem_erase.mp hp).1,
    by change (rest s).card + 1 = s.card at size; omega⟩

-- Coordinates of a move are either (b,y) if it lands above b, or (c,b) if it lands below.
private theorem coordinates {s : Finset ℕ} {y : ℕ} (hk : 2 ≤ s.card) (lt : y < top s)
    (vac : y ∉ s) :
    let t := insert y (rest s)
    top t = max y (pen s) ∧ (pen s < y → pen t = pen s) ∧ top t < top s := by
  obtain ⟨hb, hbm, _⟩ := second_facts hk
  have hv : y ∉ rest s := fun h => vac (mem_of_mem_erase h)
  have eq : top (insert y (rest s)) = max y (pen s) := by simp only [top, sup_insert, id_eq]
  exact ⟨eq, fun h => by simp only [pen, rest, eq, max_eq_left h.le, erase_insert hv],
    eq ▸ max_lt lt hbm⟩

private def label (p : ℕ) (s : Finset ℕ) :=
  (top s = pen s + 1 ∧ (pen s + s.card) % 2 = p) ∨ (p = 1 ∧ top s = s.card)

private theorem exclusive {s : Finset ℕ} : label 0 s → ¬ label 1 s := by unfold label; omega

private theorem avoids {s t : Finset ℕ} {p : ℕ} (hk : 2 ≤ s.card) (hm : move s t)
    (hp : label p s) : ¬ label p t := by
  have card := card_move hm
  have bound := card_bound t
  obtain ⟨y, lt, vac, rfl⟩ := moves.mp hm
  obtain ⟨eq, _, down⟩ := coordinates hk lt vac
  have b := second_facts hk
  have hy : y ≠ pen s := fun he => vac (he ▸ mem_of_mem_erase b.1)
  unfold label at *
  omega

-- When the prefix has a hole below b, a leftward leap can make b and its predecessor
-- the two rightmost occupied sites, even if that predecessor was already occupied.
private theorem below {s : Finset ℕ} (hk : 2 ≤ s.card) (room : s.card < pen s + 2) :
    ∃ t, move s t ∧ top t = pen s ∧ pen t + 1 = pen s := by
  obtain ⟨hb, hbm, _⟩ := second_facts hk
  let b := pen s
  have pos : 0 < b := by dsimp [b]; omega
  have size := card_erase_add_one (top_mem (card_pos.mp (by omega : 0 < s.card)))
  change (rest s).card + 1 = s.card at size
  have size' := card_erase_add_one hb
  have hole : ∃ y < b, y ∉ rest s := by
    obtain ⟨y, hy, he⟩ := exists_mem_notMem_of_card_lt_card (s := (rest s).erase b) (t := range b)
      (by rw [card_range]; change ((rest s).erase b).card + 1 = (rest s).card at size'; omega)
    exact ⟨y, mem_range.mp hy, fun h => he (mem_erase.mpr ⟨(mem_range.mp hy).ne, h⟩)⟩
  obtain ⟨y, hy, vac, keep⟩ : ∃ y < b, y ∉ rest s ∧ b - 1 ∈ insert y (rest s) := by
    by_cases occupied : b - 1 ∈ rest s
    · obtain ⟨y, hy, h⟩ := hole; exact ⟨y, hy, h, mem_insert_of_mem occupied⟩
    · exact ⟨b - 1, by omega, occupied, mem_insert_self ..⟩
  have ym : y < top s := hy.trans hbm
  have vs : y ∉ s := fun h => vac (mem_erase.mpr ⟨ym.ne, h⟩)
  let t := insert y (rest s)
  have move' : move s t := moves.mpr ⟨y, ym, vs, rfl⟩
  have eq : top t = b := (coordinates hk ym vs).1.trans (max_eq_right hy.le)
  have coin : b - 1 ∈ rest t := mem_erase.mpr ⟨by omega, keep⟩
  have lo := le_top coin
  have cb := card_move move'
  have hi := (second_facts (s := t) (by omega)).2.1
  exact ⟨t, move', eq, by change b - 1 ≤ pen t at lo; omega⟩

private theorem above {s : Finset ℕ} (hk : 2 ≤ s.card) (y : ℕ) (h : pen s < y) (lt : y < top s) :
    ∃ t, move s t ∧ top t = y ∧ pen t = pen s := by
  have vac : y ∉ s := fun hy => h.not_ge (le_top (mem_erase.mpr ⟨lt.ne, hy⟩ : y ∈ rest s))
  have eq := coordinates hk lt vac
  exact ⟨_, moves.mpr ⟨y, lt, vac, rfl⟩, eq.1.trans (max_eq_left h.le), eq.2.1 h⟩

private theorem reaches {s : Finset ℕ} {p : ℕ} (hk : 2 ≤ s.card) (hp : p ≤ 1)
    (outside : ¬ label p s) (lower : p = 1 → ¬ label 0 s) : ∃ t, move s t ∧ label p t := by
  obtain ⟨_, hbm, hsize⟩ := second_facts hk
  unfold label at outside lower
  by_cases parity : (pen s + s.card) % 2 = p
  · obtain ⟨t, hm, ht, hb⟩ := above hk (pen s + 1) (by omega) (by omega)
    exact ⟨t, hm, Or.inl ⟨by omega, by rw [hb, card_move hm]; exact parity⟩⟩
  · by_cases room : s.card < pen s + 2
    · obtain ⟨t, hm, ht, hb⟩ := below hk room
      have := card_move hm
      exact ⟨t, hm, Or.inl ⟨by omega, by omega⟩⟩
    · obtain ⟨t, hm, ht, _⟩ := above hk s.card (by omega) (by omega)
      exact ⟨t, hm, Or.inr ⟨by omega, ht.trans (card_move hm).symm⟩⟩

private abbrev Value (s : Finset ℕ) (p : ℕ) := SpragueGrundy.Equiv (game s) (nimHeap p)

private theorem classify (p : ℕ) (hp : p ≤ 1) (s : Finset ℕ) (hk : 2 ≤ s.card) :
    Value s p ↔ label p s := by
  induction p using Nat.strong_induction_on generalizing s with
  | ind p ih =>
    apply equiv_nimHeap_iff_mem_of_forall_mem_iff (game s) p {t | 2 ≤ t.card} {t | label p t} _ _ hk
    · intro a ha b hb; change 2 ≤ b.card; rw [card_move hb]; exact ha
    · intro a ha
      change label p a ↔ (∀ j < p, ¬ Value a j) ∧ ∀ b, move a b → ¬ label p b
      constructor
      · intro h; refine ⟨?_, fun _ hm => avoids ha hm h⟩
        intro j hj he
        have z := (ih j hj (by omega) a ha).mp he
        obtain rfl : j = 0 := by omega
        obtain rfl : p = 1 := by omega
        exact exclusive z h
      · rintro ⟨small, avoid⟩; by_contra hn
        obtain ⟨t, hm, h⟩ := reaches ha hp hn (fun eq hz => by
          have hlt : 0 < p := by omega
          exact small 0 hlt ((ih 0 hlt (by decide) a ha).mpr hz))
        exact avoid t hm h

-- An interval ending at k contains k+1 sites. With k coins and maximum k exactly one
-- lower site is absent, and conversely omitting any one lower site keeps k as the maximum.
private theorem one_hole {s : Finset ℕ} (hk : 2 ≤ s.card) : top s = s.card ↔
    ∃ j < s.card, s = (range (s.card + 1)).erase j := by
  let k := s.card
  constructor
  · intro e
    have sub : s ⊆ range (k + 1) := fun a ha => mem_range.mpr (by
      have := le_top ha; change top s = k at e; omega)
    have diff : ((range (k + 1)) \ s).card = 1 := by
      rw [card_sdiff_of_subset sub, card_range]; dsimp [k]; omega
    obtain ⟨j, he⟩ := card_eq_one.mp diff
    have hj : j ∈ range (k + 1) \ s := he ▸ mem_singleton_self j
    have H := mem_sdiff.mp hj
    have lk := mem_range.mp H.1
    have high : k ∈ s := by
      change s.card ∈ s; rw [← e]; exact top_mem (card_pos.mp (by omega))
    have jne : j ≠ k := fun h => H.2 (h ▸ high)
    refine ⟨j, by change j < k; omega, ?_⟩
    have eq := Finset.sdiff_sdiff_eq_self sub
    rw [he, sdiff_singleton_eq_erase] at eq
    exact eq.symm
  · rintro ⟨j, hj, he⟩
    change top s = k
    have hs : s = (range (k + 1)).erase j := he
    have hj' : j < k := hj
    apply le_antisymm
    · apply Finset.sup_le; intro a ha
      rw [hs] at ha; have := mem_range.mp (mem_of_mem_erase ha); change a ≤ k; omega
    · apply le_top; rw [hs]; exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩

/-- **Zero nimber: adjacency and even parity.**
Let $S$ be a finite set of $k\ge2$ distinct natural sites, one coin per site. Write $m$ for
the largest occupied site and $b$ for the largest after omitting $m$. In normal Max-Welter
$S$ has nimber zero exactly when $m=b+1$ and $b+k$ is even.

Source: N. B. Ho, [*The game Max-Welter*](https://arxiv.org/pdf/1202.4075v6),
arXiv:1202.4075v6 (12 November 2013), §2, Theorem 1, pp. 3–4. -/
theorem nimber_zero_iff (s : Finset ℕ) (hk : 2 ≤ s.card) :
    let m := s.sup id
    let b := (s.erase m).sup id
    SpragueGrundy.Equiv (game s) (nimHeap 0) ↔ m = b + 1 ∧ (b + s.card) % 2 = 0 := by
  simpa [label] using classify 0 (by decide) s hk

/-- **One nimber: a missing site or adjacency and odd parity.**
Let $S$ be a finite set of $k\ge2$ distinct natural sites, with largest location $m$ and
second largest $b$. In normal Max-Welter $S$ has nimber one exactly when either it occupies
all sites from $0$ through $k$ except a single $j$ with $1\le j<k$, or $m=b+1$ and $b+k$ is
odd. The first condition includes the gap immediately below $k$; some other one-hole boards
also satisfy the second condition. Neither classification is asserted for fewer than two coins.

Source: N. B. Ho, [*The game Max-Welter*](https://arxiv.org/pdf/1202.4075v6),
arXiv:1202.4075v6 (12 November 2013), §3, Theorem 2, p. 4; the omitted site is $j=\ell+1$
in Ho's notation. -/
theorem nimber_one_iff (s : Finset ℕ) (hk : 2 ≤ s.card) :
    let m := s.sup id
    let b := (s.erase m).sup id
    SpragueGrundy.Equiv (game s) (nimHeap 1) ↔
      (∃ j, 0 < j ∧ j < s.card ∧ s = (range (s.card + 1)).erase j) ∨
        (m = b + 1 ∧ (b + s.card) % 2 = 1) := by
  change Value s 1 ↔ _
  rw [classify 1 (by decide) s hk]; unfold label
  constructor
  · rintro (adj | ⟨_, high⟩)
    · exact Or.inr adj
    obtain ⟨j, hj, eq⟩ := (one_hole hk).mp high
    rcases Nat.eq_zero_or_pos j with rfl | pos
    · right
      have coin : s.card - 1 ∈ rest s := by
        apply mem_erase.mpr; refine ⟨by omega, ?_⟩
        have h : s.card - 1 ∈ (range (s.card + 1)).erase 0 :=
          mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
        rwa [← eq] at h
      have low : s.card - 1 ≤ pen s := le_top coin
      have limit := (second_facts hk).2.1
      change top s = pen s + 1 ∧ (pen s + s.card) % 2 = 1; omega
    · exact Or.inl ⟨j, pos, hj, eq⟩
  · rintro (⟨j, _, hj, eq⟩ | adj)
    · exact Or.inr ⟨rfl, (one_hole hk).mpr ⟨j, hj, eq⟩⟩
    · exact Or.inl adj

end MathlibExt.GameTheory.MaxWelter
