/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphMotionPlanningDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to GRAPH MOTION PLANNING

The construction and proof are derived here. We reduce from directed HAMPATH. Columns `(i,v)`
represent choosing vertex `v` in position `i`. At height `m`, horizontal edges advance the
position along an input arc. All copies of `v` share a cap at height `2m` with one vacancy.
A second route from the last position goes down a two-lane ramp. All columns and the ramp
meet at the entrance to a final passage ending in a leaf.

Count the robot's site as vacant. Before entering the passage for the last time the robot must
have emptied the whole passage (`lane_forced`). Charge each step one unit, offset by the fall
in the sum of vacancy heights and the robot's height. Each step's net charge is nonnegative;
only `n + 1` units are available. A column cannot be used as a shortcut: the robot cannot
climb to a cap or find enough vacancies below it to reach the bottom (`Progress.down_bound`).
The `n + 1` horizontal steps to the ramp spend the entire allowance. Thus vacancies only move
downhill, and reaching a second copy of the same vertex is impossible (`History.advance`).

Conversely, given a Hamiltonian path, bring each cap vacancy down its chosen column and walk
across at height `m`. From the bottom of the ramp, downhill slides suffice to clear the final
passage (`reach_closed` and `Closed.drain`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private abbrev Edges := List (ℕ × ℕ)

private inductive Site where
  | col (i v k : ℕ)
  | cap (v : ℕ)
  | ramp (b : Bool) (k : ℕ)
  | passage (j : ℕ)
  deriving DecidableEq

open Site

private def m (n : ℕ) := 3 * n + 6
private def len (n : ℕ) := n + m n
private def start (n : ℕ) := col 0 n (m n)
private def base := passage 0

private def height (n : ℕ) : Site → ℤ
  | col _ _ k | ramp _ k => k
  | cap _ => 2 * (m n : ℤ)
  | passage j => -(j : ℤ)

private def sites (n : ℕ) : List Site :=
  ((List.range (n + 1)).flatMap fun i => (List.range (n + 1)).flatMap fun v =>
    (List.range (2 * m n - 1)).map fun k => col i v (k + 1)) ++
  ((List.range (n + 1)).map cap ++
    ((List.range (m n)).map (fun k => ramp false (k + 1)) ++
      ((List.range (m n)).map (fun k => ramp true (k + 1)) ++
        (List.range (len n + 1)).map passage)))

private def initial (n : ℕ) : Finset Site :=
  insert (start n) (insert base (((Finset.range n).image cap) ∪
    ((Finset.range (m n)).image fun k => ramp false (k + 1))))

private def target (n : ℕ) : Finset Site :=
  insert (ramp false 1) ((Finset.range (len n + 1)).image passage)

private def link (s t n : ℕ) (es : Edges) : Site → Site → Prop
  | col i v k, col j w l =>
      (i = j ∧ v = w ∧ l = k + 1) ∨
      (k = m n ∧ l = m n ∧ j = i + 1 ∧ w < n ∧
        ((i = 0 ∧ v = n ∧ w = s) ∨ (0 < i ∧ (v, w) ∈ es)))
  | col _ v k, cap w => v = w ∧ k + 1 = 2 * m n
  | col i v k, ramp b l => i = n ∧ v = t ∧ k = m n ∧ b = false ∧ l = m n
  | ramp _ k, ramp _ l => l = k + 1
  | passage j, col _ _ k | passage j, ramp _ k => j = 0 ∧ k = 1
  | passage j, passage k => j = k + 1
  | _, _ => False

private def near (s t n : ℕ) (es : Edges) (x y : Site) :=
  link s t n es x y ∨ link s t n es y x

private def energy (n : ℕ) (A : Finset Site) : ℤ := ∑ x ∈ A, height n x

private def budget (n : ℕ) : ℕ :=
  (energy n (initial n) - energy n (target n)).toNat + m n + len n + n + 1

private def numbered (n : ℕ) := (sites n).zipIdx

noncomputable section

private def graphOf (s t n : ℕ) (es : Edges) : GraphMotionPlanningInstance := by
  classical
  exact ((sites n).length,
    (((numbered n) ×ˢ (numbered n)).filter fun p => decide (p.1.2 < p.2.2 ∧
      near s t n es p.1.1 p.2.1)).map fun p => (p.1.2, p.2.2),
    (sites n).idxOf (start n), (sites n).idxOf (passage (len n)),
    ((numbered n).filter fun p => decide (p.1 ∉ initial n)).map Prod.snd, budget n)

-- Holes include the robot's own site. They do not change when the robot moves.
private inductive Move (s t n : ℕ) (es : Edges) : Site → Finset Site → Site → Finset Site → Prop
  | walk {r y A} (e : near s t n es r y) (hy : y ∈ A) : Move s t n es r A y A
  | slide {r x y A} (e : near s t n es x y) (hx : x ∈ A) (hy : y ∉ A) (h : x ≠ r)
      (valid : y ∈ sites n) :
      Move s t n es r A r (insert y (A.erase x))

private inductive Trip (s t n : ℕ) (es : Edges) (r : Site) (A : Finset Site) :
    ℕ → Site → Finset Site → Prop
  | nil : Trip s t n es r A 0 r A
  | snoc {k x B y C} (p : Trip s t n es r A k x B) (q : Move s t n es x B y C) :
      Trip s t n es r A (k + 1) y C

private def Solved (s t n : ℕ) (es : Edges) : Prop :=
  ∃ k ≤ budget n, ∃ B, Trip s t n es (start n) (initial n) k (passage (len n)) B

variable {s t n i j k v w : ℕ} {es : Edges} {x y r : Site} {A B : Finset Site}

private theorem succ_range (l k : ℕ) : (∃ a < l, a + 1 = k) ↔ 1 ≤ k ∧ k ≤ l := by
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨k - 1, by omega, by omega⟩

@[simp] private theorem mem_col : col i v k ∈ sites n ↔
    i ≤ n ∧ v ≤ n ∧ 1 ≤ k ∧ k < 2 * m n := by
  have h : k ≤ 2 * m n - 1 ↔ k < 2 * m n := by unfold m; omega
  simp [sites, succ_range, h]

@[simp] private theorem mem_cap : cap v ∈ sites n ↔ v ≤ n := by
  simp [sites]

@[simp] private theorem mem_ramp {b : Bool} : ramp b k ∈ sites n ↔ 1 ≤ k ∧ k ≤ m n := by
  cases b <;> simp [sites, succ_range]

@[simp] private theorem mem_passage : passage j ∈ sites n ↔ j ≤ len n := by
  simp [sites]

private theorem init_mem (n : ℕ) : start n ∈ initial n := Finset.mem_insert_self ..

private theorem init_good (n : ℕ) : ∀ x ∈ initial n, x ∈ sites n := by
  simp only [initial, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  rintro x (rfl | rfl | ⟨v, hv, rfl⟩ | ⟨k, hk, rfl⟩) <;> simp [start, base, m] at * <;> omega

private theorem Trip.inv (p : Trip s t n es (start n) (initial n) k r A) :
    r ∈ A ∧ (∀ x ∈ A, x ∈ sites n) ∧ A.card = (initial n).card := by
  induction p with
  | nil => exact ⟨init_mem _, init_good _, rfl⟩
  | snoc p q ih =>
    obtain ⟨hr, ha, hc⟩ := ih
    cases q with
    | walk _ hy => exact ⟨hy, ha, hc⟩
    | slide _ hx hy h hv =>
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h, hr⟩), ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hh
        · exact hv
        · exact ha _ (Finset.mem_of_mem_erase hh)
      · rw [Finset.card_insert_of_notMem (fun hh => hy (Finset.mem_of_mem_erase hh)),
          Finset.card_erase_add_one hx, hc]

private theorem link_height (e : link s t n es x y) :
    height n x ≤ height n y ∧ height n y ≤ height n x + 1 := by
  cases x <;> cases y <;> simp only [link, height] at * <;> omega

private theorem near_height (e : near s t n es x y) : height n x ≤ height n y + 1 := by
  rcases e with h | h <;> have := link_height h <;> omega

private theorem energy_slide (n : ℕ) (hx : x ∈ A) (hy : y ∉ A) :
    energy n (insert y (A.erase x)) = energy n A - height n x + height n y := by
  unfold energy
  rw [Finset.sum_insert (fun hh => hy (Finset.mem_of_mem_erase hh)),
    ← Finset.add_sum_erase A (height n) hx]
  omega

private def lane (n : ℕ) := (Finset.range (len n + 1)).image passage

@[simp] private theorem in_lane : passage j ∈ lane n ↔ j ≤ len n := by simp [lane]

private theorem lane_card (n : ℕ) : (lane n).card = len n + 1 := by
  rw [lane, Finset.card_image_of_injective _ (fun _ _ h => Site.passage.inj h), Finset.card_range]

private theorem initial_card (n : ℕ) : (initial n).card = len n + 2 := by
  have h : Disjoint ((Finset.range n).image cap)
      ((Finset.range (m n)).image fun k => ramp false (k + 1)) := by
    simp [Finset.disjoint_left]
  unfold initial
  rw [Finset.card_insert_of_notMem (by simp [start, base]),
    Finset.card_insert_of_notMem (by simp [base]), Finset.card_union_of_disjoint h,
    Finset.card_image_of_injective _ (fun _ _ e => Site.cap.inj e),
    Finset.card_image_of_injective _ (by intro a b e; simpa using e)]
  simp [len]

private theorem lane_eq (p : Trip s t n es (start n) (initial n) k r A)
    (hr : height n r = 1) (ha : lane n ⊆ A) : A = insert r (lane n) := by
  have h : r ∉ lane n := by
    intro h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    simp only [height] at hr; omega
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset p.inv.1 ha)
  rw [p.inv.2.2, initial_card, Finset.card_insert_of_notMem h, lane_card]

private theorem lane_forced (p : Trip s t n es (start n) (initial n) k r A)
    (h : r = passage j) (ha : ∀ l, j ≤ l → l ≤ len n → passage l ∈ A) :
    ∃ u z, Trip s t n es (start n) (initial n) u z (insert z (lane n)) ∧
      height n z = 1 ∧ u + j + 1 ≤ k := by
  induction p generalizing j with
  | nil => cases h
  | @snoc k r A y B p q ih =>
    have hh := p.inv.1
    cases q with
    | walk e _ =>
      subst y
      have aux (hz : height n r = 1) (hj : j = 0) :
          ∃ u z, Trip s t n es (start n) (initial n) u z (insert z (lane n)) ∧
            height n z = 1 ∧ u + j + 1 ≤ k + 1 := by
        have hsub : lane n ⊆ A := by
          intro x hx
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
          exact ha _ (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
        exact ⟨k, r, (lane_eq p hz hsub) ▸ p, hz, by omega⟩
      cases r with
      | col | ramp => simp only [near, link, false_or] at e; exact aux (by simp [height, e]) e.1
      | cap => simp [near, link] at e
      | passage a =>
        simp [near, link] at e
        obtain ⟨u, z, h₁, h₂, h₃⟩ := ih (j := a) rfl (by
          intro l h₁ h₂
          by_cases hla : l = a
          · exact hla ▸ hh
          · exact ha l (by omega) h₂)
        exact ⟨u, z, h₁, h₂, by omega⟩
    | @slide x y A e hx hy hne hv =>
      subst r
      obtain ⟨u, z, h₁, h₂, h₃⟩ := ih (j := j) rfl (by
        intro l hl hu
        rcases Finset.mem_insert.mp (ha l hl hu) with he | he
        · subst y
          have hj : j < l := by
            by_contra ht
            exact hy (by rw [show l = j by omega]; exact hh)
          cases x <;> simp [near, link] at e
          all_goals try omega
          rename_i a
          have hza : a ≠ j := fun h => hne (congrArg passage h)
          have hval := mem_passage.mp (p.inv.2.1 _ hx)
          have hm := ha a (by omega) hval
          simp at hm
          omega
        · exact Finset.mem_of_mem_erase he)
      exact ⟨u, z, h₁, h₂, by omega⟩

private def excess (n k : ℕ) (r : Site) (A : Finset Site) : ℤ :=
  (k : ℤ) + energy n A + height n r - energy n (initial n) - m n

private theorem Move.mono (q : Move s t n es r A y B) (k : ℕ) :
    excess n k r A ≤ excess n (k + 1) y B := by
  unfold excess
  cases q with
  | walk e _ => have := near_height e; omega
  | slide e hx hy _ _ => rw [energy_slide _ hx hy]; have := near_height e; omega

private theorem init_energy (n : ℕ) : energy n (initial n) =
    m n + (n : ℤ) * (2 * (m n : ℤ)) + ∑ k ∈ Finset.range (m n), ((k : ℤ) + 1) := by
  have h : Disjoint ((Finset.range n).image cap)
      ((Finset.range (m n)).image fun k => ramp false (k + 1)) := by
    simp [Finset.disjoint_left]
  unfold energy initial
  rw [Finset.sum_insert (by simp [start, base]), Finset.sum_insert (by simp [base]),
    Finset.sum_union h, Finset.sum_image (fun _ _ _ _ e => Site.cap.inj e),
    Finset.sum_image (by intro a _ b _ e; simpa using e)]
  simp [height, start, base, add_assoc]

private theorem lane_energy (hr : height n r = 1) :
    energy n (insert r (lane n)) = 1 - ∑ k ∈ Finset.range (len n + 1), (k : ℤ) := by
  have h : r ∉ lane n := by
    intro h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    simp only [height] at hr; omega
  rw [energy, Finset.sum_insert h, hr, lane, Finset.sum_image (fun _ _ _ _ e => Site.passage.inj e)]
  simp [height, sub_eq_add_neg]

private theorem target_energy (n : ℕ) :
    energy n (target n) = 1 - ∑ k ∈ Finset.range (len n + 1), (k : ℤ) :=
  lane_energy (r := ramp false 1) (by simp [height])

private theorem budget_eq (n : ℕ) : (budget n : ℤ) =
    energy n (initial n) - energy n (target n) + m n + len n + n + 1 := by
  have h : energy n (target n) ≤ energy n (initial n) := by
    rw [init_energy, target_energy]
    have hm : 1 ≤ m n := by unfold m; omega
    have h₁ : 0 ≤ ∑ k ∈ Finset.range (m n), ((k : ℤ) + 1) :=
      Finset.sum_nonneg fun _ _ => by omega
    have h₂ : 0 ≤ ∑ k ∈ Finset.range (len n + 1), (k : ℤ) :=
      Finset.sum_nonneg fun _ _ => by omega
    have h₃ : 0 ≤ (n : ℤ) * (2 * (m n : ℤ)) := by positivity
    omega
  simp [budget, Int.toNat_of_nonneg (sub_nonneg.mpr h)]

private theorem arrive (h : Solved s t n es) :
    ∃ u z B, Trip s t n es (start n) (initial n) u z B ∧ height n z = 1 ∧
      excess n u z B ≤ n + (1 : ℤ) := by
  obtain ⟨k, hk, A, p⟩ := h
  obtain ⟨u, z, f, hz, hu⟩ := lane_forced p rfl fun l h₁ h₂ =>
    (show len n = l by omega) ▸ p.inv.1
  refine ⟨u, z, _, f, hz, ?_⟩
  have hE : energy n (insert z (lane n)) = energy n (target n) := by
    rw [lane_energy hz, target_energy]
  unfold excess
  have := budget_eq n
  omega

private def upper : Site → Prop
  | col .. | cap _ => True
  | _ => False

private def below (i v k : ℕ) : Site → Prop
  | col j w l => i = j ∧ v = w ∧ l < k
  | _ => False

open Classical in
private def count (P : Site → Prop) (A : Finset Site) : ℤ := (A.filter P).card

private theorem count_mono {P Q : Site → Prop} (h : ∀ z, P z → Q z) : count P A ≤ count Q A := by
  classical
  unfold count
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun z _ => h z))

private theorem count_step {P : Site → Prop} (hx : x ∈ A) (hy : y ∉ A)
    (e : near s t n es x y) (h : P y → ¬ P x → height n x ≤ height n y) :
    count P (insert y (A.erase x)) ≤ count P A + 1 + height n y - height n x := by
  classical
  have h₀ := near_height e
  have h₁ : (A.erase x).filter P ⊆ A.filter P := by
    intro z hz
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha, hp⟩
  have h₂ := Finset.card_le_card h₁
  unfold count
  rw [Finset.filter_insert]
  split
  · rename_i hp
    have hy' : y ∉ (A.erase x).filter P := fun hz =>
      hy (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1)
    rw [Finset.card_insert_of_notMem hy']
    by_cases hpx : P x
    · have h₃ : ((A.erase x).filter P).card < (A.filter P).card :=
        Finset.card_lt_card ⟨h₁, fun hsub => by
          have hm := hsub (Finset.mem_filter.mpr ⟨hx, hpx⟩)
          exact Finset.notMem_erase _ _ (Finset.mem_filter.mp hm).1⟩
      omega
    · have := h hp hpx; omega
  · omega

private theorem upper_closed (e : near s t n es x y) (hy : upper y) (hx : ¬ upper x) :
    height n x ≤ height n y := by
  cases x <;> cases y <;> simp [near, link, upper, height] at *
  omega

private theorem upper_bound (p : Trip s t n es (start n) (initial n) k r A) :
    count upper A ≤ n + 1 + excess n k r A := by
  classical
  induction p with
  | nil =>
    have h : (initial n).filter upper = insert (start n) ((Finset.range n).image cap) := by
      ext a
      cases a <;> simp [initial, upper, start, base]
    rw [count, h, Finset.card_insert_of_notMem (by simp [start]),
      Finset.card_image_of_injective _ (fun _ _ e => Site.cap.inj e), Finset.card_range]
    simp only [excess, start, height]; omega
  | @snoc k r A y B p q ih =>
    have hm := q.mono k
    cases q with
    | walk => omega
    | slide e hx hy _ _ =>
      have := count_step hx hy e (upper_closed e)
      unfold excess at *
      rw [energy_slide _ hx hy]
      omega

private theorem below_closed {l : ℕ} (e : near s t n es x y) (hne : x ≠ col i v l)
    (hl : l ≤ m n) (hy : below i v l y) (hx : ¬ below i v l x) :
    height n x ≤ height n y := by
  cases y <;> simp only [below] at hy
  obtain ⟨rfl, rfl, h⟩ := hy
  cases x <;> simp [near, link, below, height] at * <;> grind

private theorem below_succ {l : ℕ} (ha : col i v l ∈ A) :
    count (below i v (l + 1)) A = count (below i v l) A + 1 := by
  classical
  have he : A.filter (below i v (l + 1)) = insert (col i v l) (A.filter (below i v l)) := by
    ext z
    cases z <;> simp [below]
    grind
  rw [count, count, he, Finset.card_insert_of_notMem (by simp [below])]
  omega

private theorem below_le_upper : count (below i v k) A ≤ count upper A := by
  apply count_mono
  intro z h
  cases z <;> simp_all only [below, upper]

private def group (n w : ℕ) : Site → Prop
  | col _ v k => w = v ∧ m n ≤ k
  | cap v => w = v
  | _ => False

private theorem group_up (e : near s t n es x y) (hd : height n y + 1 = height n x)
    (h : group n w y) : group n w x ∧ (m n : ℤ) < height n x := by
  have hm : 2 ≤ m n := by unfold m; omega
  cases x <;> cases y <;> simp [group, near, link, height] at * <;> omega

private def Unique (n : ℕ) (A : Finset Site) :=
  ∀ v < n, ∀ x ∈ A, group n v x → ∀ y ∈ A, group n v y → x = y

private theorem unique_init (n : ℕ) : Unique n (initial n) := by
  have hc (v : ℕ) (hv : v < n) (x : Site) (hx : x ∈ initial n) (hg : group n v x) :
      x = cap v := by
    simp only [initial, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨u, _, rfl⟩ | ⟨k, _, rfl⟩ <;>
      simp [start, base, group] at * <;> omega
  exact fun v hv x hx gx y hy gy => (hc v hv x hx gx).trans (hc v hv y hy gy).symm

private theorem Unique.slide (ha : Unique n A) (e : near s t n es x y)
    (hd : height n y + 1 = height n x) (hx : x ∈ A) : Unique n (insert y (A.erase x)) := by
  intro v hv a h₁ ga b h₂ gb
  have f (a : Site) (h : a ∈ insert y (A.erase x)) (g : group n v a) (gy : group n v y) :
      a = y := by
    rcases Finset.mem_insert.mp h with h | h
    · exact h
    · exact (Finset.ne_of_mem_erase h (ha _ hv _ (Finset.mem_of_mem_erase h) g _ hx
        (group_up e hd gy).1)).elim
  by_cases gy : group n v y
  · exact (f _ h₁ ga gy).trans (f _ h₂ gb gy).symm
  · rcases Finset.mem_insert.mp h₁ with rfl | h₁
    · exact (gy ga).elim
    rcases Finset.mem_insert.mp h₂ with rfl | h₂
    · exact (gy gb).elim
    exact ha _ hv _ (Finset.mem_of_mem_erase h₁) ga _ (Finset.mem_of_mem_erase h₂) gb

private structure History (s n : ℕ) (es : Edges) (i v : ℕ) (A : Finset Site)
    (p : List ℕ) : Prop where
  unique : Unique n A
  nodup : p.Nodup
  length : p.length = i
  bound : ∀ w ∈ p, w < n
  head : 0 < i → p.head? = some s
  last : 0 < i → p.getLast? = some v
  chain : p.IsChain (Path.arc n es)
  spent : ∀ w ∈ p, ∀ x ∈ A, group n w x → ∃ j ≤ i, x = col j w (m n)

private theorem History.slide {p : List ℕ} (ha : History s n es i v A p)
    (e : near s t n es x y) (hd : height n y + 1 = height n x) (hx : x ∈ A) :
    History s n es i v (insert y (A.erase x)) p := by
  refine ⟨ha.unique.slide e hd hx, ha.nodup, ha.length, ha.bound, ha.head, ha.last, ha.chain, ?_⟩
  intro w hw z hz g
  rcases Finset.mem_insert.mp hz with rfl | h
  · obtain ⟨gx, h⟩ := group_up e hd g
    obtain ⟨j, _, rfl⟩ := ha.spent w hw _ hx gx
    simp [height] at h
  · exact ha.spent w hw z (Finset.mem_of_mem_erase h) g

private theorem History.advance {p : List ℕ} (ha : History s n es i v A p)
    (hw : w < n) (hedge : (i = 0 ∧ v = n ∧ w = s) ∨ (0 < i ∧ (v, w) ∈ es))
    (hc : col (i + 1) w (m n) ∈ A) : History s n es (i + 1) w A (p ++ [w]) := by
  have g : group n w (col (i + 1) w (m n)) := ⟨rfl, le_rfl⟩
  have hn : w ∉ p := by
    intro h
    obtain ⟨j, hj, he⟩ := ha.spent _ h _ hc g
    simp at he; omega
  refine ⟨ha.unique, ?_, by simp [ha.length], ?_, ?_, by simp, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨ha.nodup, List.nodup_singleton _, fun a h b hb e =>
      hn ((e.trans (List.mem_singleton.mp hb)) ▸ h)⟩
  · intro a h
    rcases List.mem_append.mp h with h | h
    · exact ha.bound a h
    · rwa [List.mem_singleton.mp h]
  · intro _
    rcases hedge with ⟨h, _, rfl⟩ | ⟨h, _⟩
    · have : p = [] := List.eq_nil_of_length_eq_zero (ha.length.trans h)
      simp [this]
    · simp [List.head?_append, ha.head h]
  · apply ha.chain.append (by simp)
    rcases hedge with ⟨h, _, _⟩ | ⟨h, hv⟩
    · have : p = [] := List.eq_nil_of_length_eq_zero (ha.length.trans h)
      simp [this]
    · have hm : v ∈ p := List.mem_of_getLast? (ha.last h)
      simpa [ha.last h] using (show Path.arc n es v w from ⟨hv, ha.bound v hm, hw⟩)
  · intro z hz a h₁ h₂
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨j, hj, e⟩ := ha.spent z h a h₁ h₂
      exact ⟨j, by omega, e⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨_, le_rfl, ha.unique _ hw _ h₁ h₂ _ hc g⟩

private structure Progress (s n : ℕ) (es : Edges) (i v l : ℕ) (A : Finset Site) (q : ℤ) : Prop where
  steps : i ≤ q
  climb : (l : ℤ) - m n + i ≤ q
  depth : count (below i v l) A + m n - l ≤ n + 1 + q
  hist : q = i → l = m n → ∃ p, History s n es i v A p

private theorem Progress.down_bound {l : ℕ} {q : ℤ} (f : Progress s n es i v l A q)
    (hq : q ≤ n + 1) : 1 < l ∧ l + 1 < 2 * m n := by
  have ht := f.depth
  have hc := f.climb
  have hm : 3 * n + 6 = m n := rfl
  have h : 0 ≤ count (below i v l) A := Int.natCast_nonneg _
  omega

private theorem Progress.slide {l : ℕ} {q q' : ℤ} (f : Progress s n es i v l A q)
    (e : near s t n es x y) (hx : x ∈ A) (hy : y ∉ A) (hne : x ≠ col i v l)
    (he : q' = q + 1 + height n y - height n x)
    (hu : count upper (insert y (A.erase x)) ≤ n + 1 + q') :
    Progress s n es i v l (insert y (A.erase x)) q' := by
  have h := near_height e
  obtain ⟨h₁, h₂, h₃, h₄⟩ := f
  refine ⟨by omega, by omega, ?_, ?_⟩
  · by_cases hl : l ≤ m n
    · have := count_step hx hy e (below_closed e hne hl); omega
    · have := below_le_upper (A := insert y (A.erase x)) (i := i) (v := v) (k := l); omega
  · intro hq hl
    obtain ⟨p, hp⟩ := h₄ (by omega) hl
    exact ⟨_, hp.slide e (by omega) hx⟩

private theorem Progress.walk {l l' : ℕ} {q q' : ℤ} (f : Progress s n es i v l A q)
    (e : near s t n es (col i v l) (col j w l')) (hx : col i v l ∈ A) (hy : col j w l' ∈ A)
    (he : q' = q + 1 + l' - l) (hu : count upper A ≤ n + 1 + q') :
    Progress s n es j w l' A q' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := f
  simp only [near, link] at e
  rcases e with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hw, h⟩) |
    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, _, _⟩)
  · exact ⟨by omega, by omega, by rw [below_succ hx]; omega, by intro; omega⟩
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · have := below_le_upper (A := A) (i := i + 1) (v := w) (k := m n); omega
    · intro hq _
      obtain ⟨p, hp⟩ := h₄ (by omega) rfl
      exact ⟨_, hp.advance hw h hy⟩
  · rw [below_succ hy] at h₃
    exact ⟨by omega, by omega, by omega, by intro hq hl; omega⟩
  · have := below_le_upper (A := A) (i := j) (v := w) (k := m n)
    exact ⟨by omega, by omega, by omega, by intro; omega⟩

private theorem progress_or_path (hn : 0 < n) (p : Trip s t n es (start n) (initial n) k r A)
    (hq : excess n k r A ≤ n + 1) :
    (∃ i v l, r = col i v l ∧ Progress s n es i v l A (excess n k r A)) ∨
      ∃ p, IsHamPath n es s t p := by
  induction p with
  | nil =>
    have h₁ := upper_bound (Trip.nil (s := s) (t := t) (n := n) (es := es)
      (r := start n) (A := initial n))
    have h₂ := below_le_upper (i := 0) (v := n) (k := m n) (A := initial n)
    have hz : excess n 0 (start n) (initial n) = 0 := by simp [excess, start, height]
    refine .inl ⟨0, n, m n, rfl, by omega, by omega, by omega, fun _ _ =>
      ⟨[], unique_init n, by simp, rfl, by simp, by simp, by simp, by simp, by simp⟩⟩
  | @snoc k x A y B p q ih =>
    have hu := upper_bound (p.snoc q)
    have hpre := (q.mono k).trans hq
    rcases ih hpre with ⟨i, v, l, rfl, h⟩ | h
    · obtain ⟨hl, hh⟩ := h.down_bound hpre
      cases q with
      | slide e hx hy hne _ =>
        exact .inl ⟨i, v, l, rfl, h.slide e hx hy hne (by
          unfold excess
          rw [energy_slide _ hx hy]; omega) hu⟩
      | walk e hy =>
        cases y with
        | col j w l' =>
          exact .inl ⟨j, w, l', rfl, h.walk e p.inv.1 hy (by
            simp only [excess, height]; omega) hu⟩
        | cap w => simp [near, link] at e; omega
        | passage j => simp [near, link] at e; omega
        | ramp b d =>
          simp only [near, link, or_false] at e
          obtain ⟨hi, hv, hl', hb, hd⟩ := e
          subst i v l b d
          have hsteps := h.steps
          have heq : excess n k (col n t (m n)) A = n := by
            simp only [excess, height] at hsteps hq ⊢; omega
          obtain ⟨p, hp⟩ := h.hist heq rfl
          exact .inr ⟨p, hp.nodup, hp.length, hp.bound, hp.head hn, hp.last hn, hp.chain⟩
    · exact .inr h

private def Reach (s t n : ℕ) (es : Edges) (q : ℤ) (r : Site) (A : Finset Site) :=
  ∃ k, Trip s t n es (start n) (initial n) k r A ∧ excess n k r A = q

variable {q : ℤ}

private theorem Reach.walk (h : Reach s t n es q r A) (e : near s t n es r y) (hy : y ∈ A)
    {q' : ℤ} (hq : q' = q + 1 + height n y - height n r) : Reach s t n es q' y A := by
  obtain ⟨k, p, rfl⟩ := h
  refine ⟨k + 1, p.snoc (.walk e hy), ?_⟩
  unfold excess at *; omega

private theorem Reach.shift (h : Reach s t n es q r A) (e : near s t n es x y)
    (hd : height n y + 1 = height n x) (hx : x ∈ A) (hxr : x ≠ r) (hv : y ∈ sites n)
    (P : Site → Prop) (hf : ∀ z, P z → z ∈ A) (hpx : ¬ P x) :
    ∃ B, Reach s t n es q r B ∧ (∀ z, P z → z ∈ B) ∧ y ∈ B := by
  by_cases hy : y ∈ A
  · exact ⟨_, h, hf, hy⟩
  obtain ⟨k, p, rfl⟩ := h
  refine ⟨insert y (A.erase x), ⟨k + 1, p.snoc (.slide e hx hy hxr hv), ?_⟩, ?_,
    Finset.mem_insert_self ..⟩
  · unfold excess; rw [energy_slide _ hx hy]; omega
  · intro z hz
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hpx (e ▸ hz), hf z hz⟩)

private def keep (n : ℕ) (p : List ℕ) : Site → Prop
  | cap w => w < n ∧ w ∉ p
  | ramp false k => 1 ≤ k ∧ k ≤ m n
  | _ => False

private theorem prepare {p : List ℕ} {l : ℕ} (hi : i + 1 ≤ n) (hv : v < n)
    (hp : ∀ z, keep n p z → z ∈ A) (hr : Reach s t n es q (col i w (m n)) A)
    (hl : m n ≤ l) (hl' : l < 2 * m n) (hc : col (i + 1) v l ∈ A) :
    ∃ B, Reach s t n es q (col i w (m n)) B ∧ (∀ z, keep n p z → z ∈ B) ∧
      col (i + 1) v (m n) ∈ B := by
  induction l, hl using Nat.le_induction generalizing A with
  | base => exact ⟨A, hr, hp, hc⟩
  | succ l hl ih =>
    have hm : 1 ≤ m n := by unfold m; omega
    obtain ⟨B, hB, hpB, hcB⟩ := hr.shift (x := col (i + 1) v (l + 1)) (y := col (i + 1) v l)
      (.inr (.inl ⟨rfl, rfl, rfl⟩)) (by simp [height]) hc (by simp)
      (mem_col.mpr ⟨hi, hv.le, by omega, by omega⟩) _ hp (by simp [keep])
    exact ih hpB hB (by omega) hcB

private theorem choose_slot {p : List ℕ} (hi : i + 1 ≤ n) (hv : v < n) (hn : v ∉ p)
    (hp : ∀ z, keep n p z → z ∈ A) (hr : Reach s t n es q (col i w (m n)) A) :
    ∃ B, Reach s t n es q (col i w (m n)) B ∧ (∀ z, keep n (p ++ [v]) z → z ∈ B) ∧
      col (i + 1) v (m n) ∈ B := by
  have hm : 1 ≤ m n := by unfold m; omega
  have h : ∀ z, keep n (p ++ [v]) z → z ∈ A := by
    intro z hz
    apply hp
    cases z <;> simp [keep] at * <;> grind
  obtain ⟨B, hB, hpB, hcB⟩ := hr.shift (x := cap v) (y := col (i + 1) v (2 * m n - 1))
    (.inr ⟨rfl, by omega⟩) (by simp only [height]; omega) (hp (cap v) ⟨hv, hn⟩) (by simp)
    (mem_col.mpr ⟨hi, hv.le, by omega, by omega⟩) _ h (by simp [keep])
  exact prepare hi hv hpB hB (by omega) (by omega) hcB

private theorem follow (p : List ℕ) (nd : p.Nodup) (hl : p.length ≤ n)
    (bound : ∀ v ∈ p, v < n) (head : p ≠ [] → p.head? = some s)
    (chain : p.IsChain (Path.arc n es)) (t : ℕ) :
    ∃ A, Reach s t n es p.length (col p.length (p.getLast?.getD n) (m n)) A ∧
      ∀ z, keep n p z → z ∈ A := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨initial n, ⟨0, .nil, by simp [excess, height]⟩, ?_⟩
    rintro (⟨i, v, k⟩ | v | ⟨b, k⟩ | j) h
    · cases h
    · simp [initial, h.1, start, base]
    · cases b
      · have h' : 1 ≤ k ∧ k ≤ m n := h
        simp [initial, start, base, succ_range, h']
      · cases h
    · cases h
  | append_singleton p v ih =>
    have hv := bound v (by simp)
    rw [List.length_append, List.length_singleton] at hl
    rw [List.nodup_append] at nd
    have hn : v ∉ p := fun h => nd.2.2 v h v (by simp) rfl
    have hp (h : p ≠ []) : p.head? = some s := by
      rw [← head (by simp), List.head?_append_of_ne_nil _ h]
    obtain ⟨A, hr, ha⟩ := ih nd.1 (by omega) (fun w hw => bound w (by simp [hw]))
      hp chain.left_of_append
    obtain ⟨B, hrB, hb, hc⟩ := choose_slot hl hv hn ha hr
    have he : near s t n es (col p.length (p.getLast?.getD n) (m n))
        (col (p.length + 1) v (m n)) := by
      refine .inl (.inr ⟨rfl, rfl, rfl, hv, ?_⟩)
      by_cases h : p = []
      · subst p; exact .inl ⟨rfl, rfl, Option.some.inj (head (by simp))⟩
      · have hc' := chain.rel_getLast_head_of_append h (by simp)
        refine .inr ⟨List.length_pos_of_ne_nil h, ?_⟩
        simpa [List.getLast?_eq_some_getLast h] using hc'.1
    simp only [List.length_append, List.length_singleton, List.getLast?_append_of_ne_nil _
      (List.cons_ne_nil _ _), List.getLast?_singleton, Option.getD_some]
    exact ⟨_, hrB.walk he hc (by simp [height]), hb⟩

private theorem reach_ramp {p : List ℕ} (hp : IsHamPath n es s t p) :
    ∃ A, Reach s t n es (n + 1) (ramp false 1) A := by
  obtain ⟨nd, hl, hb, hh, ht, hc⟩ := hp
  obtain ⟨A, hr, ha⟩ := follow p nd hl.le hb (fun _ => hh) hc t
  rw [hl, ht, Option.getD_some] at hr
  have hm : 1 ≤ m n := by unfold m; omega
  have htop : Reach s t n es (n + 1) (ramp false (m n)) A :=
    hr.walk (y := ramp false (m n)) (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (ha (ramp false (m n)) ⟨hm, le_rfl⟩) (by simp [height])
  have down (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m n) : Reach s t n es (n + 1) (ramp false j) A := by
    induction hjm using Nat.decreasingInduction with
    | self => exact htop
    | of_succ j hjm ih =>
      exact (ih (by omega)).walk (y := ramp false j) (.inr rfl)
        (ha (ramp false j) ⟨hj, hjm.le⟩) (by simp [height]; omega)
  exact ⟨A, down 1 le_rfl hm⟩

private def Closed (s t n : ℕ) (es : Edges) (A : Finset Site) :=
  ∀ x ∈ A, x ≠ ramp false 1 → ∀ y ∈ sites n, link s t n es y x →
    height n y + 1 = height n x → y ∈ A

private theorem reach_closed (hr : Reach s t n es q (ramp false 1) A) :
    ∃ B, Reach s t n es q (ramp false 1) B ∧ Closed s t n es B := by
  classical
  let F := (sites n).toFinset.powerset.filter fun S => Reach s t n es q (ramp false 1) S
  have hf {S} : S ∈ F ↔ Reach s t n es q (ramp false 1) S := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨_, p, _⟩ := h
    exact Finset.mem_powerset.mpr fun z hz => List.mem_toFinset.mpr (p.inv.2.1 z hz)
  obtain ⟨B, hb, hmin⟩ := Finset.exists_min_image F (energy n) ⟨_, hf.mpr hr⟩
  refine ⟨_, hf.mp hb, ?_⟩
  intro x hx hx' y hy e hd
  by_contra h
  obtain ⟨k, p, he⟩ := hf.mp hb
  have hq : Reach s t n es q (ramp false 1) (insert y (B.erase x)) := by
    refine ⟨_, p.snoc (.slide (.inr e) hx h hx' hy), ?_⟩
    unfold excess at he ⊢
    rw [energy_slide _ hx h]; omega
  have := hmin _ (hf.mpr hq)
  rw [energy_slide _ hx h] at this; omega

private theorem Closed.drain (hc : Closed s t n es A) (hx : x ∈ A) (hv : x ∈ sites n)
    (hr : x ≠ ramp false 1) (hh : 0 < height n x) : base ∈ A := by
  have drainCol (i v k : ℕ) (ha : col i v k ∈ A) (hv : col i v k ∈ sites n) : base ∈ A := by
    obtain ⟨hi, hv', hk, hk'⟩ := mem_col.mp hv
    clear hv
    induction k, hk using Nat.le_induction with
    | base => exact hc _ ha (by simp) _ (by simp [base]) ⟨rfl, rfl⟩ (by simp [height, base])
    | succ k hk ih =>
      have hm : col i v k ∈ sites n := mem_col.mpr ⟨hi, hv', hk, by omega⟩
      exact ih (hc _ ha (by simp) _ hm (.inl ⟨rfl, rfl, rfl⟩) (by simp [height])) (by omega)
  cases x with
  | col => exact drainCol _ _ _ hx hv
  | cap v =>
    have hm : col 0 v (2 * m n - 1) ∈ sites n := by
      have := mem_cap.mp hv
      simp [m]; omega
    exact drainCol _ _ _ (hc _ hx (by simp) _ hm ⟨rfl, by unfold m; omega⟩
      (by simp only [height, m]; omega)) hm
  | passage j => simp [height] at hh; omega
  | ramp b k =>
    obtain ⟨hk, hk'⟩ := mem_ramp.mp hv
    clear hv
    induction k, hk using Nat.le_induction generalizing b with
    | base => exact hc _ hx hr _ (by simp [base]) ⟨rfl, rfl⟩ (by simp [height, base])
    | succ k hk ih =>
      have hm : ramp true k ∈ sites n := mem_ramp.mpr ⟨hk, by omega⟩
      exact ih (b := true) (hc _ hx hr _ hm rfl (by simp [height])) (by simp)
        (by simp [height]; omega) (by omega)

private theorem sites_nodup (n : ℕ) : (sites n).Nodup := by
  have colnd (i : ℕ) : ((List.range (n + 1)).flatMap fun v =>
      (List.range (2 * m n - 1)).map fun k => col i v (k + 1)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => List.nodup_range.map (by intro a b he; simpa using he), ?_⟩
    apply List.nodup_range.imp
    intro a b hab z hza hzb
    simp at hza hzb
    grind
  unfold sites
  refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨fun i _ => colnd i, ?_⟩, ?_, ?_⟩
  · apply List.nodup_range.imp
    intro a b hab z hza hzb
    simp at hza hzb
    grind
  · refine List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ h => Site.cap.inj h), ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨List.nodup_range.map (by intro a b h; simpa using h), ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨List.nodup_range.map (by intro a b h; simpa using h),
          List.nodup_range.map (fun _ _ h => Site.passage.inj h), ?_⟩
        simp
      · simp; grind
    · simp; grind
  · simp; grind

private abbrev Ix (n : ℕ) := Fin (sites n).length
private def tag (a : Ix n) := (sites n).get a
private def ix (h : x ∈ sites n) : Ix n := ⟨_, List.idxOf_lt_length_of_mem h⟩

private theorem tag_inj : Function.Injective (tag (n := n)) :=
  List.nodup_iff_injective_get.mp (sites_nodup n)

@[simp] private theorem tag_ix (h : x ∈ sites n) : tag (ix h) = x :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem h)

private theorem tag_mem (a : Ix n) : tag a ∈ sites n := List.get_mem _ _

private theorem num_mem (a : Ix n) : (tag a, a.val) ∈ numbered n := by
  rw [numbered, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  exact ⟨a.isLt, rfl⟩

private theorem num_eq {p : Site × ℕ} (hp : p ∈ numbered n) :
    ∃ a : Ix n, p = (tag a, a.val) := by
  rw [numbered, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
  obtain ⟨h, he⟩ := hp
  exact ⟨⟨_, h⟩, Prod.ext he.symm rfl⟩

private theorem num_inj {p q : Site × ℕ} (hp : p ∈ numbered n) (hq : q ∈ numbered n)
    (he : p.2 = q.2) : p = q := by
  obtain ⟨a, rfl⟩ := num_eq hp
  obtain ⟨b, rfl⟩ := num_eq hq
  rw [show a = b from Fin.ext he]

private theorem num_nd (n : ℕ) : (numbered n).Nodup := by
  apply List.Nodup.of_map Prod.snd
  rw [numbered, List.zipIdx_map_snd]
  exact List.nodup_range' ..

private theorem near_neq (e : near s t n es x y) : x ≠ y := by
  rintro rfl
  cases x <;> simp [near, link] at e

private theorem edge_mem {a b : ℕ} : (a, b) ∈ (graphOf s t n es).2.1 ↔
    ∃ u v : Ix n, u.val = a ∧ v.val = b ∧ u.val < v.val ∧ near s t n es (tag u) (tag v) := by
  classical
  simp only [graphOf, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨h, hlt, he⟩, ha, hb⟩
    obtain ⟨hp, hq⟩ := List.mem_product.mp h
    obtain ⟨u, rfl⟩ := num_eq hp
    obtain ⟨v, rfl⟩ := num_eq hq
    exact ⟨u, v, ha, hb, hlt, he⟩
  · rintro ⟨u, v, rfl, rfl, hlt, he⟩
    exact ⟨_, ⟨List.mem_product.mpr ⟨num_mem u, num_mem v⟩, hlt, he⟩, rfl, rfl⟩

private theorem adj_iff (a b : Ix n) : (Graph (graphOf s t n es)).Adj a b ↔
    near s t n es (tag a) (tag b) := by
  change a ≠ b ∧ ((a.val, b.val) ∈ (graphOf s t n es).2.1 ∨
    (b.val, a.val) ∈ (graphOf s t n es).2.1) ↔ _
  rw [edge_mem, edge_mem]
  simp only [Fin.val_inj]
  constructor
  · rintro ⟨_, (⟨_, _, rfl, rfl, _, he⟩ | ⟨_, _, rfl, rfl, _, he⟩)⟩
    · exact he
    · exact Or.symm he
  · intro he
    have h : a ≠ b := fun h => near_neq he (congrArg tag h)
    refine ⟨h, ?_⟩
    rcases lt_or_gt_of_ne h with h | h
    · exact .inl ⟨a, b, rfl, rfl, h, he⟩
    · exact .inr ⟨b, a, rfl, rfl, h, Or.symm he⟩

private def network (s t n : ℕ) (es : Edges) : SimpleGraph (Ix n) := Graph (graphOf s t n es)

private theorem nearer (s t : ℕ) (es : Edges) (hv : x ∈ sites n) (hne : x ≠ base) :
    ∃ y ∈ sites n, near s t n es x y ∧ (height n y).natAbs < (height n x).natAbs := by
  have hm : 2 ≤ m n := by unfold m; omega
  cases x with
  | col i v k =>
    rw [mem_col] at hv
    by_cases h : k = 1
    · subst k; exact ⟨base, by simp [base], .inr ⟨rfl, rfl⟩, by simp [height, base]⟩
    exact ⟨col i v (k - 1), mem_col.mpr (by omega), .inr (Or.inl ⟨rfl, rfl, by omega⟩),
      by simp [height]; omega⟩
  | cap v =>
    rw [mem_cap] at hv
    exact ⟨col 0 v (2 * m n - 1), mem_col.mpr (by omega), .inr ⟨rfl, by omega⟩,
      by simp only [height]; omega⟩
  | ramp b k =>
    rw [mem_ramp] at hv
    by_cases h : k = 1
    · subst k; exact ⟨base, by simp [base], .inr ⟨rfl, rfl⟩, by simp [height, base]⟩
    exact ⟨ramp b (k - 1), mem_ramp.mpr (by omega), .inr (by simp only [link]; omega),
      by simp [height]; omega⟩
  | passage j =>
    rw [mem_passage] at hv
    simp [base] at hne
    exact ⟨passage (j - 1), mem_passage.mpr (by omega), .inl (by simp only [link]; omega),
      by simp [height]; omega⟩

private theorem net_connected (s t n : ℕ) (es : Edges) : (network s t n es).Connected := by
  let b : Ix n := ix (x := base) (by simp [base])
  have hb : tag b = base := tag_ix _
  have aux (l : ℕ) (a : Ix n) (hl : (height n (tag a)).natAbs = l) :
      (network s t n es).Reachable a b := by
    induction l using Nat.strong_induction_on generalizing a with
    | ind l ih =>
      by_cases h : tag a = base
      · rw [tag_inj (h.trans hb.symm)]
      obtain ⟨y, hy, e, hlt⟩ := nearer s t es (tag_mem a) h
      have hadj : (network s t n es).Adj a (ix hy) :=
        (adj_iff _ _).mpr (by rw [tag_ix]; exact e)
      exact hadj.reachable.trans (ih _ (by rw [tag_ix]; omega) (ix hy) rfl)
  exact (SimpleGraph.connected_iff _).mpr ⟨fun a c => (aux _ a rfl).trans (aux _ c rfl).symm, ⟨b⟩⟩

private theorem obstacle_iff (s t : ℕ) (es : Edges) (a : Ix n) :
    a.val ∈ (graphOf s t n es).2.2.2.2.1 ↔ tag a ∉ initial n := by
  simp only [graphOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨hp, h⟩, e⟩
    obtain ⟨b, rfl⟩ := num_eq hp
    rwa [show a = b from Fin.ext e.symm]
  · exact fun h => ⟨_, ⟨num_mem a, h⟩, rfl⟩

private theorem wf (s t n : ℕ) (es : Edges) : WellFormed (graphOf s t n es) := by
  classical
  have hs := init_good n _ (init_mem n)
  refine ⟨⟨?_, ?_⟩, net_connected s t n es, List.idxOf_lt_length_of_mem hs,
    List.idxOf_lt_length_of_mem (show passage (len n) ∈ sites n by simp), ?_, ?_, ?_,
    show 0 < budget n by unfold budget; omega⟩
  · apply List.Nodup.map_on _ (((num_nd n).product (num_nd n)).filter _)
    rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ e
    obtain ⟨ha,hb⟩ := List.mem_product.mp (List.mem_filter.mp h₁).1
    obtain ⟨hc,hd⟩ := List.mem_product.mp (List.mem_filter.mp h₂).1
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (num_inj ha hc h₁) (num_inj hb hd h₂)
  · rintro ⟨a,b⟩ h
    obtain ⟨u,v,rfl,rfl,hlt,_⟩ := edge_mem.mp h
    refine ⟨u.isLt, v.isLt, hlt.ne, ?_⟩
    intro h
    obtain ⟨x,y,hx,hy,he,_⟩ := edge_mem.mp h
    dsimp only at hx hy; omega
  · apply List.Nodup.map_on _ ((num_nd n).filter _)
    exact fun _ hp _ hq => num_inj (List.mem_filter.mp hp).1 (List.mem_filter.mp hq).1
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨u, rfl⟩ := num_eq (List.mem_filter.mp hp).1
    exact u.isLt
  · change (ix hs).val ∉ (graphOf s t n es).2.2.2.2.1
    rw [obstacle_iff, tag_ix, not_not]
    exact init_mem n

private def occ (n : ℕ) (A : Finset Site) : Finset (Ix n) :=
  Finset.univ.filter fun a => tag a ∉ A

@[simp] private theorem mem_occ {a : Ix n} : a ∈ occ n A ↔ tag a ∉ A := by simp [occ]

private theorem occ_init (s t n : ℕ) (es : Edges) : occ n (initial n) =
    Finset.univ.filter fun a : Ix n => a.val ∈ (graphOf s t n es).2.2.2.2.1 := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_occ, obstacle_iff]

private theorem occ_slide (a b : Ix n) (hne : a ≠ b) (A : Finset Site) :
    occ n (insert (tag a) (A.erase (tag b))) = insert b ((occ n A).erase a) := by
  ext z
  have h₁ : tag z = tag a ↔ z = a := tag_inj.eq_iff
  have h₂ : tag z = tag b ↔ z = b := tag_inj.eq_iff
  simp only [mem_occ, Finset.mem_insert, Finset.mem_erase, h₁]
  grind

private theorem to_trip (R : ℕ → Ix n) (O : ℕ → Finset (Ix n))
    (hr : tag (R 0) = start n) (ho : O 0 = occ n (initial n))
    (h : ∀ j < k, Step (network s t n es) (R j) (O j) (R (j + 1)) (O (j + 1))) :
    ∃ A, Trip s t n es (start n) (initial n) k (tag (R k)) A ∧ O k = occ n A := by
  induction k with
  | zero => rw [hr]; exact ⟨_, .nil, ho⟩
  | succ k ih =>
    obtain ⟨A, p, he⟩ := ih (fun j hj => h j (by omega))
    have q := h k (by omega)
    rw [he] at q
    rcases q with ⟨e, hy, hO⟩ | ⟨hR, a, ha, b, e, hb, hne, hO⟩
    · exact ⟨_, p.snoc (.walk ((adj_iff _ _).mp e) (by simpa using hy)), hO⟩
    · rw [hR]
      refine ⟨_, p.snoc (.slide (x := tag b) (y := tag a)
        ((adj_iff _ _).mp e.symm) (by simpa using hb) (mem_occ.mp ha)
        (fun h => hne (tag_inj h)) (tag_mem a)), ?_⟩
      rw [occ_slide _ _ e.ne, hO]

private theorem from_trip (p : Trip s t n es (start n) (initial n) k r A) :
    ∃ (R : ℕ → Ix n) (O : ℕ → Finset (Ix n)), tag (R 0) = start n ∧ O 0 = occ n (initial n) ∧
      tag (R k) = r ∧ O k = occ n A ∧
      ∀ j < k, Step (network s t n es) (R j) (O j) (R (j + 1)) (O (j + 1)) := by
  induction p with
  | nil =>
    exact ⟨fun _ => ix (init_good n _ (init_mem n)), fun _ => occ n (initial n), tag_ix _, rfl,
      tag_ix _, rfl, by simp⟩
  | @snoc k x A y B p q ih =>
    obtain ⟨R, O, hr, ho, hx, he, hs⟩ := ih
    have hvalid := (p.snoc q).inv
    let a := ix (hvalid.2.1 _ hvalid.1)
    have ha : tag a = y := tag_ix _
    have hstep : Step (network s t n es) (R k) (O k) a (occ n B) := by
      rw [he]
      cases q with
      | walk e hy =>
        exact .inl ⟨(adj_iff _ _).mpr (by rw [hx, ha]; exact e), by simp [ha, hy], rfl⟩
      | @slide u v _ e hu hv hne hv' =>
        let b := ix (p.inv.2.1 _ hu)
        let c := ix hv'
        have hb : tag b = u := tag_ix _
        have hc : tag c = v := tag_ix _
        have hadj : (network s t n es).Adj c b := (adj_iff _ _).mpr (by rw [hb,hc]; exact Or.symm e)
        refine .inr ⟨tag_inj (ha.trans hx.symm), c, mem_occ.mpr (hc.symm ▸ hv), b,
          hadj, by simp [hb, hu], fun h => hne (hb.symm.trans ((congrArg tag h).trans hx)), ?_⟩
        rw [← occ_slide c b hadj.ne, hb, hc]
    refine ⟨fun j => if j ≤ k then R j else a, fun j => if j ≤ k then O j else occ n B,
      by simpa using hr, by simpa using ho, by simpa using ha, by simp, ?_⟩
    intro j hj
    by_cases h : j = k
    · subst j; simpa using hstep
    · simpa [show j ≤ k by omega, show j + 1 ≤ k by omega] using hs j (by omega)

-- Transfer between the numbered graph and the vacancy model.

private theorem graph_correct (s t n : ℕ) (es : Edges) :
    WellFormed (graphOf s t n es) ∧
      (GraphMotionPlanningFeasible (graphOf s t n es) ↔ Solved s t n es) := by
  have hi (a : Ix n) (x : Site) : a.val = (sites n).idxOf x ↔ tag a = x := by
    constructor
    · intro e
      have h : (sites n).idxOf x < (sites n).length := e ▸ a.isLt
      exact (congrArg tag (show a = ⟨_, h⟩ from Fin.ext e)).trans (List.getElem_idxOf h)
    · rintro rfl
      exact (List.get_idxOf (sites_nodup n) a).symm
  refine ⟨wf s t n es, ?_⟩
  change (∃ k ≤ budget n, ∃ (R : ℕ → Ix n) (O : ℕ → Finset (Ix n)),
    (R 0).val = (sites n).idxOf (start n) ∧ O 0 = Finset.univ.filter
      (fun a : Ix n => a.val ∈ (graphOf s t n es).2.2.2.2.1) ∧
    (R k).val = (sites n).idxOf (passage (len n)) ∧
      ∀ j < k, Step (network s t n es) (R j) (O j) (R (j + 1)) (O (j + 1))) ↔ _
  simp only [hi, ← occ_init]
  constructor
  · rintro ⟨k, hk, R, O, hs, ho, ht, h⟩
    obtain ⟨A, p, _⟩ := to_trip R O hs ho h
    exact ⟨k, hk, A, ht ▸ p⟩
  · rintro ⟨k, hk, A, p⟩
    obtain ⟨R, O, hs, ho, ht, _, h⟩ := from_trip p
    exact ⟨k, hk, R, O, hs, ho, ht, h⟩

private theorem of_path {p : List ℕ} (hp : IsHamPath n es s t p) : Solved s t n es := by
  obtain ⟨A, hA⟩ := reach_ramp hp
  obtain ⟨B, ⟨k, p, hq⟩, hc⟩ := reach_closed hA
  have hB : B = target n := by
    by_cases hf : B ⊆ target n
    · apply Finset.eq_of_subset_of_card_le hf
      change (insert (ramp false 1) (lane n)).card ≤ _
      rw [Finset.card_insert_of_notMem (by simp [lane]), lane_card, p.inv.2.2, initial_card]
    obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp hf
    have hv := p.inv.2.1 _ hx
    change x ∉ insert (ramp false 1) (lane n) at hn
    rw [Finset.mem_insert, not_or] at hn
    have hpos : 0 < height n x := by
      cases x <;> simp [height, m] at hv ⊢ <;> try omega
      exact (hn.2 (in_lane.mpr hv)).elim
    have hb := hc.drain hx hv hn.1 hpos
    apply lane_eq p (by simp [height])
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    clear hj hz
    induction j with
    | zero => exact hb
    | succ j ih =>
      exact hc _ (ih (by omega)) (by simp) (passage (j + 1)) (mem_passage.mpr hj') rfl
        (by simp [height])
  subst B
  have h₀ : Reach s t n es (n + 1) base (target n) :=
    Reach.walk (y := base) ⟨k, p, hq⟩ (.inr ⟨rfl, rfl⟩)
      (Finset.mem_insert_of_mem (in_lane.mpr (Nat.zero_le _))) (by simp [base, height])
  have walk (j : ℕ) (hj : j ≤ len n) : Reach s t n es (n + 1) (passage j) (target n) := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      exact (ih (by omega)).walk (y := passage (j + 1)) (.inr rfl)
        (Finset.mem_insert_of_mem (in_lane.mpr hj)) (by simp [height])
  obtain ⟨l, f, hl⟩ := walk (len n) le_rfl
  refine ⟨l, ?_, _, f⟩
  have := budget_eq n
  simp only [excess, height] at hl
  omega

private theorem to_path (hn : 0 < n) (h : Solved s t n es) : ∃ p, IsHamPath n es s t p := by
  obtain ⟨u, z, B, p, hz, hq⟩ := arrive h
  rcases progress_or_path hn p hq with ⟨i, v, l, rfl, f⟩ | hp
  · have := (f.down_bound hq).1
    simp only [height] at hz
    omega
  · exact hp

open MetaMathlibExt (BitstringEncoding)
open PolyRaw (pair fst snd const listMap listFlatMap)
open FrameLoop

private abbrev Code := ℕ × ℕ × ℕ × ℕ

private def code : Site → Code
  | col i v k => (0, i, v, k)
  | cap v => (1, 0, v, 0)
  | ramp false k => (2, 0, 0, k)
  | ramp true k => (3, 0, 0, k)
  | passage j => (4, 0, 0, j)

private def unpack (c : Code) :=
  match c.1 with
  | 0 => col c.2.1 c.2.2.1 c.2.2.2
  | 1 => cap c.2.2.1
  | 2 => ramp false c.2.2.2
  | 3 => ramp true c.2.2.2
  | _ => passage c.2.2.2

private theorem unpack_code (x : Site) : unpack (code x) = x := by
  cases x with
  | ramp b _ => cases b <;> rfl
  | _ => rfl

private local instance instSiteEncoding : BitstringEncoding Site where
  encode x := bitEncode (code x)
  decode u := (bitDecode u).map unpack
  decode_encode x := by simp [unpack_code]

section Raw

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawCode {f : α → Site} : PolyRaw (fun a => code (f a)) ↔ PolyRaw f := Iff.rfl

open Classical in
private def Test (P : α → Prop) := PolyRaw (fun a => decide (P a))

private theorem Test.of_bool {P : α → Prop} {f : α → Bool} (hf : PolyRaw f)
    (he : ∀ a, f a = true ↔ P a) : Test P := by
  classical
  apply hf.congr
  intro a
  rw [Bool.eq_iff_iff, he, decide_eq_true_eq]

private theorem Test.congr {P Q : α → Prop} (hp : Test P) (he : ∀ a, P a ↔ Q a) : Test Q := by
  rwa [show Q = P from (funext fun a => propext (he a)).symm]

private theorem Test.and {P Q : α → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun a => P a ∧ Q a) := by
  unfold Test at hp hq
  exact Test.of_bool (PolyRaw.boolOp Bool.and hp hq) (by simp)

private theorem Test.or {P Q : α → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun a => P a ∨ Q a) := by
  unfold Test at hp hq
  exact Test.of_bool (PolyRaw.boolOp Bool.or hp hq) (by simp)

private theorem Test.not {P : α → Prop} (hp : Test P) : Test (fun a => ¬ P a) := by
  unfold Test at hp
  exact Test.of_bool (hp.ite (const false) (const true)) (by simp)

private theorem eqT {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : Test (fun a => f a = g a) :=
  Test.of_bool ((hf.pair hg).comp PolyRaw.natEq) (by simp)

private theorem ltT {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : Test (fun a => f a < g a) :=
  Test.of_bool ((hf.pair hg).comp PolyRaw.natLt) (by simp)

open Classical in
private theorem rawFilter {L : α → List β} (h : PolyRaw L) (P : α → β → Prop)
    (hp : Test (fun q : α × β => P q.1 q.2)) :
    PolyRaw (fun a => (L a).filter fun z => decide (P a z)) := by
  unfold Test at hp
  have f := listFlatMap (f := fun a z => if decide (P a z) then [z] else []) h
    (hp.ite (PolyRaw.singleton snd) PolyRaw.nil)
  apply f.congr
  intro a
  induction L a with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, ih]; by_cases h : P a b <;> simp [h]

private theorem memT {f g : α → ℕ} {E : α → Edges} (hf : PolyRaw f) (hg : PolyRaw g)
    (he : PolyRaw E) : Test (fun a => (f a, g a) ∈ E a) := by
  have h := rawFilter he (fun a z => f a = z.1 ∧ g a = z.2)
    ((eqT (fst.comp hf) (snd.comp fst)).and (eqT (fst.comp hg) (snd.comp snd)))
  refine (ltT (const 0) (h.comp PolyRaw.length)).congr fun a => ?_
  rw [List.length_pos_iff_exists_mem]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,_⟩, hz, h₁, h₂⟩; rwa [h₁, h₂]
  · exact fun h => ⟨_, h, rfl, rfl⟩

private theorem addP {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a + g a) := (hf.pair hg).comp BinaryNatArith.natAdd_raw

private theorem mulP {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a * g a) := (hf.pair hg).comp BinaryNatArith.natMul_raw

private theorem mP {N : α → ℕ} (hn : PolyRaw N) : PolyRaw (fun a => m (N a)) :=
  addP (mulP (const 3) hn) (const 6)

private theorem lenP {N : α → ℕ} (hn : PolyRaw N) : PolyRaw (fun a => len (N a)) :=
  addP hn (mP hn)

private theorem rawLink {S T N : α → ℕ} {E : α → Edges} {X Y : α → Site}
    (hs : PolyRaw S) (ht : PolyRaw T) (hn : PolyRaw N) (he : PolyRaw E)
    (hx : PolyRaw X) (hy : PolyRaw Y) :
    Test (fun a => link (S a) (T a) (N a) (E a) (X a) (Y a)) := by
  have a := (rawCode.mpr hx).comp fst
  have b := (rawCode.mpr hy).comp fst
  have i := ((rawCode.mpr hx).comp snd).comp fst
  have j := ((rawCode.mpr hy).comp snd).comp fst
  have v := (((rawCode.mpr hx).comp snd).comp snd).comp fst
  have w := (((rawCode.mpr hy).comp snd).comp snd).comp fst
  have k := (((rawCode.mpr hx).comp snd).comp snd).comp snd
  have l := (((rawCode.mpr hy).comp snd).comp snd).comp snd
  have hstep := ((eqT i j).and ((eqT v w).and (eqT l (k.comp PolyRaw.succ))))
  have harc := ((eqT i (const 0)).and ((eqT v hn).and (eqT w hs))).or
    ((ltT (const 0) i).and (memT v w he))
  have hor := (eqT k (mP hn)).and ((eqT l (mP hn)).and
    ((eqT j (i.comp PolyRaw.succ)).and ((ltT w hn).and harc)))
  have h₁ := (eqT a (const 0)).and ((eqT b (const 0)).and (hstep.or hor))
  have h₂ := (eqT a (const 0)).and ((eqT b (const 1)).and
    ((eqT v w).and (eqT (k.comp PolyRaw.succ) (mulP (const 2) (mP hn)))))
  have h₃ := (eqT a (const 0)).and ((eqT b (const 2)).and ((eqT i hn).and
    ((eqT v ht).and ((eqT k (mP hn)).and (eqT l (mP hn))))))
  have ra := (eqT a (const 2)).or (eqT a (const 3))
  have rb := (eqT b (const 2)).or (eqT b (const 3))
  have h₄ := ra.and (rb.and (eqT l (k.comp PolyRaw.succ)))
  have h₅ := (eqT a (const 4)).and (((eqT b (const 0)).or rb).and
    ((eqT k (const 0)).and (eqT l (const 1))))
  have h₆ := (eqT a (const 4)).and ((eqT b (const 4)).and (eqT k (l.comp PolyRaw.succ)))
  refine (h₁.or (h₂.or (h₃.or (h₄.or (h₅.or h₆))))).congr fun z => ?_
  clear h₁ h₂ h₃ h₄ h₅ h₆ ra rb hor hstep harc a b i j v w k l
  cases X z <;> cases Y z <;> (try casesm* Bool) <;> simp [link, code]

private theorem rawSiteEq {X Y : α → Site} (hx : PolyRaw X) (hy : PolyRaw Y) :
    Test (fun a => X a = Y a) := by
  have x := rawCode.mpr hx
  have y := rawCode.mpr hy
  have h := (eqT (x.comp fst) (y.comp fst)).and
    ((eqT ((x.comp snd).comp fst) ((y.comp snd).comp fst)).and
      ((eqT (((x.comp snd).comp snd).comp fst) (((y.comp snd).comp snd).comp fst)).and
        (eqT (((x.comp snd).comp snd).comp snd) (((y.comp snd).comp snd).comp snd))))
  refine h.congr fun a => ?_
  have inj : Function.Injective code := Function.LeftInverse.injective unpack_code
  rw [← inj.eq_iff (a := X a) (b := Y a)]
  simp [Prod.ext_iff]

private theorem startP {N : α → ℕ} (hn : PolyRaw N) : PolyRaw (fun a => start (N a)) :=
  rawCode.mp (pair (const 0) (pair (const 0) (pair hn (mP hn))))

private theorem initT {N : α → ℕ} {X : α → Site} (hn : PolyRaw N) (hx : PolyRaw X) :
    Test (fun a => X a ∈ initial (N a)) := by
  have c := rawCode.mpr hx
  have k := ((c.comp snd).comp snd).comp snd
  have hcap := (eqT (c.comp fst) (const 1)).and (ltT (((c.comp snd).comp snd).comp fst) hn)
  have hr := (eqT (c.comp fst) (const 2)).and
    ((ltT (const 0) k).and (ltT k ((mP hn).comp PolyRaw.succ)))
  refine ((rawSiteEq hx (startP hn)).or ((rawSiteEq hx (const base)).or (hcap.or hr))).congr
    fun a => ?_
  cases X a with
  | ramp b i =>
    cases b <;> simp [initial, start, base, code, succ_range]
    omega
  | _ => simp [initial, start, base, code]

private theorem idxP {N : α → ℕ} {X : α → Site} (hl : PolyRaw (fun a => numbered (N a)))
    (hx : PolyRaw X) (hm : ∀ a, X a ∈ sites (N a)) :
    PolyRaw (fun a => (sites (N a)).idxOf (X a)) := by
  classical
  have hf := rawFilter hl (fun a p => p.1 = X a) (rawSiteEq (snd.comp fst) (fst.comp hx))
  have one (a : α) : ((numbered (N a)).filter fun p => decide (p.1 = X a)) =
      [(X a, (sites (N a)).idxOf (X a))] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup ((num_nd _).filter _) (List.nodup_singleton _)).mpr
    intro p
    rw [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
    constructor
    · rintro ⟨h, he⟩
      obtain ⟨b, rfl⟩ := num_eq h
      have h' : tag b = X a := he
      rw [← h']
      exact Prod.ext rfl (List.get_idxOf (sites_nodup _) _).symm
    · rintro rfl
      refine ⟨?_, rfl⟩
      have hv := num_mem (ix (hm a))
      rw [tag_ix] at hv
      exact hv
  obtain ⟨F, hF, he⟩ := listMap (f := fun _ => Prod.snd) hf (snd.comp snd)
  refine ⟨firstFrame ∘ F, hF.comp polyFirstFrame, fun a => ?_⟩
  rw [Function.comp_apply, he]
  have h : ((numbered (N a)).filter (fun p => @decide (p.1 = X a) (Classical.propDecidable _))) =
      [(X a, (sites (N a)).idxOf (X a))] := by
    rw [← one a]
    apply List.filter_congr
    intro z _
    simp
  simp only [h, List.map_cons, List.map_nil, PolyRaw.encode_cons, firstFrame_delimit]

private theorem sitesP {u : α → List Bool} (hu : PolyRaw u) :
    PolyRaw (fun a => sites (u a).length) := by
  let n := fun a => (u a).length
  have triple := (hu.append hu).append hu
  have r : PolyRaw (fun a => List.range (n a + 1)) :=
    ((hu.append (const [false])).comp PolyRaw.rangeLength).congr fun a => by simp [n]
  have r₂ : PolyRaw (fun a => List.range (2 * m (n a) - 1)) :=
    (((triple.append triple).append (const (List.replicate 11 false))).comp
      PolyRaw.rangeLength).congr fun a => by simp [n, m]; congr 1; omega
  have rm : PolyRaw (fun a => List.range (m (n a))) :=
    ((triple.append (const (List.replicate 6 false))).comp PolyRaw.rangeLength).congr
      fun a => by simp [n, m]; congr 1; omega
  have rl : PolyRaw (fun a => List.range (len (n a) + 1)) :=
    (((hu.append triple).append (const (List.replicate 7 false))).comp PolyRaw.rangeLength).congr
      fun a => by simp [n, len, m]; congr 1; omega
  unfold sites
  refine PolyRaw.append ?_ (PolyRaw.append ?_ (PolyRaw.append ?_ (PolyRaw.append ?_ ?_)))
  · refine listFlatMap (f := fun a i => (List.range (n a + 1)).flatMap fun v =>
      (List.range (2 * m (n a) - 1)).map fun k => col i v (k + 1)) r ?_
    refine listFlatMap (f := fun p v => (List.range (2 * m (n p.1) - 1)).map fun k =>
      col p.2 v (k + 1)) (fst.comp r) ?_
    refine listMap (f := fun p k => col p.1.2 p.2 (k + 1)) ((fst.comp fst).comp r₂) ?_
    exact rawCode.mp (pair (const 0) (pair ((fst.comp fst).comp snd)
      (pair (fst.comp snd) (snd.comp PolyRaw.succ))))
  · exact listMap (f := fun _ => cap) r (rawCode.mp
      (pair (const 1) (pair (const 0) (pair snd (const 0)))))
  · exact listMap (f := fun _ k => ramp false (k + 1)) rm (rawCode.mp
      (pair (const 2) (pair (const 0) (pair (const 0) (snd.comp PolyRaw.succ)))))
  · exact listMap (f := fun _ k => ramp true (k + 1)) rm (rawCode.mp
      (pair (const 3) (pair (const 0) (pair (const 0) (snd.comp PolyRaw.succ)))))
  · exact listMap (f := fun _ => passage) rl (rawCode.mp
      (pair (const 4) (pair (const 0) (pair (const 0) snd))))

private def triangle (n : ℕ) := n * (n - 1) / 2

private theorem budget_formula (n : ℕ) : budget n =
    m n + n * (2 * m n) + triangle (m n) + m n + triangle (len n + 1) + m n + len n + n := by
  have h (a : ℕ) : (triangle a : ℤ) = ∑ i ∈ Finset.range a, (i : ℤ) := by
    unfold triangle
    rw [← Finset.sum_range_id, Nat.cast_sum]
  apply Int.ofNat_inj.mp
  rw [budget_eq, init_energy, target_energy, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, h]
  omega

private theorem triangleP {f : α → ℕ} (h : PolyRaw f) : PolyRaw (fun a => triangle (f a)) := by
  have hs : PolyRaw (fun a => f a - 1) := (h.pair (const 1)).comp BinaryNatArith.natSub_raw
  exact ((mulP h hs).pair (const 2)).comp BinaryNatArith.natDiv_raw

private theorem budgetP {N : α → ℕ} (hn : PolyRaw N) : PolyRaw (fun a => budget (N a)) := by
  have h := mP hn
  have h₁ := addP (addP h (mulP hn (mulP (const 2) h))) (triangleP h)
  have h₂ := addP (addP h₁ h) (triangleP ((lenP hn).comp PolyRaw.succ))
  exact (addP (addP (addP h₂ h) (lenP hn)) hn).congr fun _ => (budget_formula _).symm

private theorem crossP {L : α → List β} (hl : PolyRaw L) :
    PolyRaw (fun a => L a ×ˢ L a) := by
  exact listFlatMap (f := fun a x => (L a).map (Prod.mk x)) hl
    (listMap (f := fun (p : α × β) (y : β) => (p.2, y)) (fst.comp hl) ((fst.comp snd).pair snd))

private theorem graphP {S T : α → ℕ} {u : α → List Bool} {E : α → Edges}
    (hs : PolyRaw S) (ht : PolyRaw T) (hu : PolyRaw u) (he : PolyRaw E) :
    PolyRaw (fun a => graphOf (S a) (T a) (u a).length (E a)) := by
  classical
  let N := fun a => (u a).length
  have hn : PolyRaw N := hu.comp PolyRaw.length
  have hl := sitesP hu
  have hz : PolyRaw (fun a => numbered (N a)) := hl.comp PolyRaw.zipIdx
  have h₁ := idxP hz (startP hn) (fun a => init_good (N a) _ (init_mem _))
  have h₂ : PolyRaw (fun a => passage (len (N a))) :=
    rawCode.mp (pair (const 4) (pair (const 0) (pair (const 0) (lenP hn))))
  have h₃ := idxP hz h₂ (fun _ => mem_passage.mpr le_rfl)
  have obs := rawFilter hz (fun a p => p.1 ∉ initial (N a))
    (initT (fst.comp hn) (snd.comp fst)).not
  have edges := rawFilter (crossP hz) (fun a p => p.1.2 < p.2.2 ∧
      near (S a) (T a) (N a) (E a) p.1.1 p.2.1) (by
    refine Test.and (ltT ((snd.comp fst).comp snd) ((snd.comp snd).comp snd)) ?_
    exact Test.or (rawLink (fst.comp hs) (fst.comp ht) (fst.comp hn) (fst.comp he)
      ((snd.comp fst).comp fst) ((snd.comp snd).comp fst))
      (rawLink (fst.comp hs) (fst.comp ht) (fst.comp hn) (fst.comp he)
        ((snd.comp snd).comp fst) ((snd.comp fst).comp fst)))
  have e := listMap (f := fun _ p => (p.1.2, p.2.2)) edges
    (pair ((snd.comp fst).comp snd) ((snd.comp snd).comp snd))
  have o := listMap (f := fun _ => Prod.snd) obs (snd.comp snd)
  refine (pair (hl.comp PolyRaw.length) (pair e (pair h₁ (pair h₃ (pair o (budgetP hn)))))).congr
    fun a => ?_
  simp only [graphOf, N, Prod.mk.injEq, true_and, and_true]
  constructor <;> apply congrArg (List.map _) <;> apply List.filter_congr <;> intro z _ <;> simp

end Raw

open StreamScan

private abbrev Word := List Bool
private abbrev Source := Word × Word × Word × List (Word × Word)

-- Keep the input in unary. The first endpoint of an edge is framed once more
-- than the other fields, since the edge itself is a single list element.
private def extra (u : Word) : Word := u.flatMap fun b => [true, b]

private def output (state : Fin 5) (u : Word) := if state = 3 then extra u else u

private def advance : Fin 5 → Fin 5
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | _ => 3

private def convert (q : Fin 5) (b : Bool) : Fin 5 × Word :=
  if b then (q, output q [true, true, true, true, true, false]) else (advance q, output q [false])

private def ticks (k : ℕ) := List.replicate k true

private theorem segment (state : Fin 5) (k : ℕ) (rest : Word) :
    scan convert (fun _ => []) state (ticks k ++ false :: rest) =
    output state (delimit (bitEncode (ticks k))) ++
      scan convert (fun _ => []) (advance state) rest := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show ticks (k + 1) = true :: ticks k from List.replicate_succ, List.cons_append, scan]
    change output state [true, true, true, true, true, false] ++
      scan convert (fun _ => []) state (ticks k ++ false :: rest) = _
    rw [ih]
    by_cases h : state = 3 <;> simp only [output, h, ite_true, ite_false] <;> rfl

private theorem extra_delimit (u v : Word) : extra u ++ delimit v = delimit (u ++ v) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change true :: b :: (extra u ++ delimit v) = _
    rw [ih]; rfl

private def unaryEdges (es : Edges) := es.map fun e => (ticks e.1, ticks e.2)

private theorem scan_edges (es : Edges) : scan convert (fun _ => []) 3 (edgeBits es) =
    bitEncode (unaryEdges es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    rw [HamVerify.edgeBits_cons]
    change scan convert (fun _ => []) 3 (ticks u ++ false :: (ticks v ++ false :: edgeBits es)) =
      bitEncode ((ticks u, ticks v) :: unaryEdges es)
    rw [segment]
    change extra (delimit (bitEncode (ticks u))) ++
      scan convert (fun _ => []) 4 (ticks v ++ false :: edgeBits es) = _
    rw [segment, PolyRaw.encode_cons, PolyRaw.encode_pair]
    change extra (delimit (bitEncode (ticks u))) ++
      (delimit (bitEncode (ticks v)) ++ scan convert (fun _ => []) 3 (edgeBits es)) = _
    rw [ih, ← List.append_assoc, extra_delimit]

private theorem scan_source (s t n : ℕ) (es : Edges) :
    scan convert (fun _ => []) 0 (Path.encodeP s t n es) =
      bitEncode (ticks s, ticks t, ticks n, unaryEdges es) := by
  rw [Path.encodeP, encodeE_eq]
  change scan convert (fun _ => []) 0
    (ticks s ++ false :: (ticks t ++ false :: (ticks n ++ false :: edgeBits es))) = _
  rw [segment, segment, segment]
  change delimit (bitEncode (ticks s)) ++ (delimit (bitEncode (ticks t)) ++
    (delimit (bitEncode (ticks n)) ++ scan convert (fun _ => []) 3 (edgeBits es))) = _
  rw [scan_edges]; rfl

private theorem poly_graph : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ s t n es, F (Path.encodeP s t n es) = bitEncode (graphOf s t n es) := by
  have hs : PolyRaw (fun a : Source => a.1.length) := fst.comp PolyRaw.length
  have ht : PolyRaw (fun a : Source => a.2.1.length) := (snd.comp fst).comp PolyRaw.length
  have hn : PolyRaw (fun a : Source => a.2.2.1) := (snd.comp snd).comp fst
  have he : PolyRaw (fun a : Source => a.2.2.2.map (fun e => (e.1.length, e.2.length))) := by
    refine listMap (f := fun _ (e : Word × Word) => (e.1.length, e.2.length))
      ((snd.comp snd).comp snd) ?_
    exact (snd.comp fst |>.comp PolyRaw.length).pair ((snd.comp snd).comp PolyRaw.length)
  obtain ⟨F, hF, hf⟩ := graphP hs ht hn he
  refine ⟨F ∘ scan convert (fun _ => []) 0, (polyScan ..).comp hF, fun s t n es => ?_⟩
  rw [Function.comp_apply, scan_source, hf]
  simp [unaryEdges, ticks, Function.comp_def]

/-- **SAT reduces to GRAPH MOTION PLANNING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Papadimitriou, Raghavan, Sudan and Tamaki (1994);
Călinescu, Dumitrescu and Pach (2008); Crescenzi and Kann, MINIMUM GRAPH MOTION PLANNING. -/
public theorem satDec_polyManyOneRed_graphMotionPlanning :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphMotionPlanningDec := by
  obtain ⟨F, hF, spec⟩ := poly_graph
  refine ⟨F ∘ reduceHam, isPolyTime_reduceHam.comp hF, fun x => ?_⟩
  have correct (s t n : ℕ) (es : Edges) (hn : 0 < n) : hamPathDec (Path.encodeP s t n es) =
      graphMotionPlanningDec (F (Path.encodeP s t n es)) := by
    obtain ⟨wf, iff⟩ := graph_correct s t n es
    rw [spec, Bool.eq_iff_iff, hamPathDec_encodeP, graphMotionPlanningDec, bitDecode_bitEncode]
    simp only [decide_eq_true_eq, wf, true_and, iff]
    exact ⟨fun ⟨_, hp⟩ => of_path hp, to_path hn⟩
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, reduceHam]
  split
  · exact correct _ _ (_ + 1) _ (Nat.succ_pos _)
  · exact correct 0 0 2 [] (by decide)

end

end MetaMathlibExt.Complexity.NPComplete.GraphMotionPlanning
