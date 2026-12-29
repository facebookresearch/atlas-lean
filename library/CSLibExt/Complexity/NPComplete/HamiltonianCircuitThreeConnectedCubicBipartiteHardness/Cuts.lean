/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Cubic

/-!
# Connectivity of the selector cores

Removing the bridge vertex leaves a core with two rails between 1 and 2. The
short rail uses two vertices per hexagon and the long one four. Their interiors
are disjoint and cover the hexagons. One failed vertex cannot disconnect a core.
With two failures, each surviving component meets an end or a cross connection.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

namespace Selector

/-- With at most two losses, two distinct lost points account for all the losses. -/
@[expose] public def TwoLosses {V : Type*} (lost : V → Prop) : Prop :=
  ∀ ⦃x y z⦄, lost x → lost y → x ≠ y → lost z → z = x ∨ z = y

private def span (b : Bool) (k : ℕ) := if b then 4 * k + 1 else 2 * k + 1

private def rail (k : ℕ) (b : Bool) (t : ℕ) : ℕ :=
  if t = 0 then 1 else if t = span b k then 2 else
    if b then 6 * ((t - 1) / 4) + 5 + (t - 1) % 4
    else 6 * ((t - 1) / 2) + 3 + (t - 1) % 2

private def core (k p : ℕ) : Prop := 1 ≤ p ∧ p < width k

private def lane (b : Bool) (p : ℕ) : Prop :=
  if b then p % 6 ≠ 3 ∧ p % 6 ≠ 4 else p % 6 = 3 ∨ p % 6 = 4

variable {k : ℕ} {lost P : ℕ → Prop}

private theorem rail_core (b : Bool) {t : ℕ} (ht : t ≤ span b k) : core k (rail k b t) := by
  cases b <;> simp only [core, width, rail, span, Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;>
    split_ifs <;> omega

set_option maxHeartbeats 600000 in
-- The rail adjacency test has two end cases and a residue case at each interior step.
private theorem rail_step (hk : 0 < k) (b : Bool) {t : ℕ} (ht : t < span b k) :
    near k (rail k b t) (rail k b (t + 1)) := by
  have hn : t ≠ span b k := ht.ne
  by_cases hz : t = 0
  · subst t
    have h : 1 ≠ span b k := by cases b <;> simp [span] <;> omega
    cases b <;> simp [rail, h, near, forward]
  by_cases he : t + 1 = span b k
  · right
    simp only [rail, hz, hn, he, ↓reduceIte]
    have pos : span b k ≠ 0 := by omega
    simp only [pos, ↓reduceIte]
    refine .inr (.inr (.inl ⟨rfl, ?_⟩))
    cases b <;> simp only [span, Bool.false_eq_true, ↓reduceIte] at he ⊢ <;> omega
  left
  simp only [rail, hz, hn, Nat.succ_ne_zero, he, ↓reduceIte, Nat.add_sub_cancel]
  refine .inr (.inr (.inr ⟨?_, ?_⟩))
  · split <;> omega
  · cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases odd : (t - 1) % 2 = 0
      · exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    | true =>
      simp only [↓reduceIte]
      by_cases last : (t - 1) % 4 = 3
      · exact .inr (.inr (.inr ⟨by omega, by omega⟩))
      · exact .inl ⟨by omega, by omega⟩

private theorem rail_inj (b : Bool) {s t : ℕ} (hs : s ≤ span b k) (ht : t ≤ span b k)
    (h : rail k b s = rail k b t) : s = t := by
  cases b <;> simp only [rail, span, Bool.false_eq_true, ↓reduceIte] at hs ht h <;>
    split_ifs at h <;> omega

private theorem rail_range (b : Bool) {p : ℕ} (hp : core k p) :
    (∃ t ≤ span b k, rail k b t = p) ↔ p ≤ 2 ∨ lane b p := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    cases b <;> simp only [rail, lane, span, Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;>
      split_ifs <;> omega
  · intro h
    unfold core width at hp
    by_cases hp₁ : p = 1
    · exact ⟨0, Nat.zero_le _, by simp [rail, hp₁]⟩
    by_cases hp₂ : p = 2
    · exact ⟨span b k, le_rfl, by cases b <;> simp [rail, span, hp₂]⟩
    cases b with
    | false =>
      change p ≤ 2 ∨ p % 6 = 3 ∨ p % 6 = 4 at h
      refine ⟨2 * ((p - 3) / 6) + (p - 3) % 6 + 1, ?_, ?_⟩ <;>
        simp only [rail, span, Bool.false_eq_true, ↓reduceIte] <;>
        first | omega | (split_ifs <;> first | contradiction | omega)
    | true =>
      change p ≤ 2 ∨ p % 6 ≠ 3 ∧ p % 6 ≠ 4 at h
      refine ⟨4 * ((p - 3) / 6) + (p - 3) % 6 - 1, ?_, ?_⟩ <;>
        simp only [rail, span, ↓reduceIte] <;> first | omega | (split_ifs <;> omega)

private def Compatible (k : ℕ) (lost P : ℕ → Prop) :=
  ∀ ⦃x y⦄, core k x → core k y → near k x y → ¬ lost x → ¬ lost y → (P x ↔ P y)

private theorem uniform_path (hk : 0 < k) (h : Compatible k lost P) (b : Bool)
    {s t : ℕ} (hle : s ≤ t) (ht : t ≤ span b k)
    (good : ∀ i, s ≤ i → i ≤ t → ¬ lost (rail k b i)) :
    P (rail k b s) ↔ P (rail k b t) := by
  induction t with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hle; rfl
  | succ t ih =>
    by_cases e : s = t + 1
    · rw [e]
    have le : s ≤ t := by omega
    have lt : t < span b k := ht
    exact (ih le lt.le (fun i hi hi' => good i hi (by omega))).trans
      (h (rail_core b lt.le) (rail_core b ht) (rail_step hk b lt)
        (good t le (by omega)) (good _ hle le_rfl))

private theorem blocked (hk : 0 < k) (h : Compatible k lost P) {p : ℕ} (hp : core k p)
    (good : ¬ lost p) (bad : ¬ P p) (start : ¬ lost 1 → P 1) (stop : ¬ lost 2 → P 2)
    {b : Bool} (hb : lane b p) : ∃ x y, lost x ∧ lost y ∧ x ≠ y ∧ core k x ∧ core k y ∧
      (x ≤ 2 ∨ lane b x) ∧ (y ≤ 2 ∨ lane b y) := by
  obtain ⟨t, ht, rfl⟩ := (rail_range b hp).mpr (.inr hb)
  have left : ∃ i, i ≤ t ∧ lost (rail k b i) := by
    by_contra hn
    have live (i) (hi : i ≤ t) : ¬ lost (rail k b i) := fun e => hn ⟨i, hi, e⟩
    apply bad
    apply (uniform_path hk h b (Nat.zero_le t) ht (fun i _ => live i)).mp
    have zero := live 0 (Nat.zero_le _)
    simp only [rail, ↓reduceIte] at zero ⊢
    exact start zero
  have right : ∃ j, t ≤ j ∧ j ≤ span b k ∧ lost (rail k b j) := by
    by_contra hn
    have live (j) (hj : t ≤ j) (hj' : j ≤ span b k) : ¬ lost (rail k b j) :=
      fun e => hn ⟨j, hj, hj', e⟩
    apply bad
    apply (uniform_path hk h b ht le_rfl live).mpr
    have last := live _ ht le_rfl
    have eq : rail k b (span b k) = 2 := by cases b <;> simp [rail, span]
    rw [eq] at last ⊢
    exact stop last
  obtain ⟨i, hi, li⟩ := left
  obtain ⟨j, hj, hj', lj⟩ := right
  have hi' := hi.trans ht
  refine ⟨_, _, li, lj, ?_, rail_core b hi', rail_core b hj',
    (rail_range _ (rail_core b hi')).mp ⟨_, hi', rfl⟩,
    (rail_range _ (rail_core b hj')).mp ⟨_, hj', rfl⟩⟩
  intro eq
  have := rail_inj b hi' hj' eq
  exact good ((show i = t by omega) ▸ li)

/-- If at most one core vertex is lost, a predicate preserved on the remaining
edges of the core is constant there, provided the selector has a hexagon. -/
public theorem core_uniform (hk : 0 < k)
    (h : ∀ ⦃x y⦄, 1 ≤ x → x < width k → 1 ≤ y → y < width k → near k x y →
      ¬ lost x → ¬ lost y → (P x ↔ P y))
    (one : ∀ x y, 1 ≤ x → x < width k → 1 ≤ y → y < width k → lost x → lost y → x = y) :
    ∃ Q : Prop, ∀ p, 1 ≤ p → p < width k → ¬ lost p → (P p ↔ Q) := by
  classical
  have cmp : Compatible k lost P := fun _ _ hx hy => h hx.1 hx.2 hy.1 hy.2
  have agree (h₁ : ¬ lost 1) (h₂ : ¬ lost 2) : P 1 ↔ P 2 := by
    have clear : ∃ b : Bool, ∀ i, i ≤ span b k → ¬ lost (rail k b i) := by
      by_contra hn
      have fail (b : Bool) : ∃ p, core k p ∧ 2 < p ∧ lane b p ∧ lost p := by
        by_contra no
        apply hn
        refine ⟨b, fun i hi hi' => ?_⟩
        have hc := rail_core b hi
        have gt : 2 < rail k b i := by
          by_contra e
          have hge := hc.1
          have eq : rail k b i = 1 ∨ rail k b i = 2 := by omega
          rcases eq with eq | eq <;> rw [eq] at hi' <;> contradiction
        exact no ⟨_, hc, gt, ((rail_range b hc).mp ⟨_, hi, rfl⟩).resolve_left gt.not_ge, hi'⟩
      obtain ⟨x, hx, -, lx, dx⟩ := fail false
      obtain ⟨y, hy, -, ly, dy⟩ := fail true
      obtain rfl := one x y hx.1 hx.2 hy.1 hy.2 dx dy
      simp only [lane, Bool.false_eq_true, ↓reduceIte] at lx ly
      omega
    obtain ⟨b, hb⟩ := clear
    have eq := uniform_path hk cmp b (Nat.zero_le _) le_rfl (fun i _ => hb i)
    cases b <;> simpa [rail, span] using eq
  let Q := if lost 1 then P 2 else P 1
  have start (h₁ : ¬ lost 1) : P 1 ↔ Q := by simp [Q, h₁]
  have stop (h₂ : ¬ lost 2) : P 2 ↔ Q := by
    by_cases h₁ : lost 1
    · simp [Q, h₁]
    · exact (agree h₁ h₂).symm.trans (start h₁)
  refine ⟨Q, ?_⟩
  intro p hp hp' good
  let A := fun i => P i ↔ Q
  have ca : Compatible k lost A := fun _ _ hu hv he h₁ h₂ =>
    iff_congr (cmp hu hv he h₁ h₂) Iff.rfl
  obtain ⟨b, hb⟩ : ∃ b : Bool, lane b p := by
    by_cases e : p % 6 = 3 ∨ p % 6 = 4
    · exact ⟨false, e⟩
    · exact ⟨true, not_or.mp e⟩
  by_contra hn
  obtain ⟨x, y, dx, dy, ne, hx, hy, -, -⟩ :=
    blocked hk ca ⟨hp, hp'⟩ good hn start stop hb
  exact ne (one x y hx.1 hx.2 hy.1 hy.2 dx dy)

set_option maxHeartbeats 650000 in
-- Check the two rung directions and the two paths from a rung to a cross-link contact.
/-- In a selector with at least one hexagon and at most two lost positions, a predicate
preserved on surviving core edges holds throughout the surviving core if it holds at each
surviving end and each surviving cross-link contact of every hexagon. -/
public theorem core_anchored (hk : 0 < k) (loss : TwoLosses lost)
    (h : ∀ ⦃x y⦄, 1 ≤ x → x < width k → 1 ≤ y → y < width k → near k x y →
      ¬ lost x → ¬ lost y → (P x ↔ P y))
    (start : ¬ lost 1 → P 1) (stop : ¬ lost 2 → P 2)
    (pins : ∀ j < k, (¬ lost (6 * j + 6) → P (6 * j + 6)) ∧
      (¬ lost (6 * j + 7) → P (6 * j + 7))) :
    ∀ p, 1 ≤ p → p < width k → ¬ lost p → P p := by
  have cmp : Compatible k lost P := fun _ _ hx hy => h hx.1 hx.2 hy.1 hy.2
  have clear {v : ℕ} {b : Bool} (hv : core k v) (live : ¬ lost v) (bad : ¬ P v)
      (hb : lane b v) (z : ℕ) (hz : 2 < z) (hz' : ¬ lane b z) : ¬ lost z := by
    obtain ⟨x, y, dx, dy, hne, -, -, hx, hy⟩ := blocked hk cmp hv live bad start stop hb
    intro dz
    rcases loss dx dy hne dz with rfl | rfl
    · exact hz' (hx.resolve_left hz.not_ge)
    · exact hz' (hy.resolve_left hz.not_ge)
  have held {z : ℕ} (hz : 3 ≤ z) (hz' : z < width k) (hp : z % 6 = 0 ∨ z % 6 = 1)
      (live : ¬ lost z) : P z := by
    unfold width at hz'
    rcases hp with hp | hp
    · have eq : z = 6 * ((z - 6) / 6) + 6 := by omega
      exact eq.symm ▸ (pins ((z - 6) / 6) (by omega)).1 (by rwa [← eq])
    · have eq : z = 6 * ((z - 7) / 6) + 7 := by omega
      exact eq.symm ▸ (pins ((z - 7) / 6) (by omega)).2 (by rwa [← eq])
  have top {p} (hp : 3 ≤ p) (hp' : p < width k) (live : ¬ lost p) (hb : lane false p) : P p := by
    by_contra bad
    have free := clear ⟨by omega, hp'⟩ live bad hb
    obtain ⟨q, z, hq, hq', hz, hz', lq, lz, pin, pq, qz⟩ :
        ∃ q z, 3 ≤ q ∧ q < width k ∧ 3 ≤ z ∧ z < width k ∧ ¬ lane false q ∧ ¬ lane false z ∧
          (z % 6 = 0 ∨ z % 6 = 1) ∧ near k p q ∧ near k q z := by
      change p % 6 = 3 ∨ p % 6 = 4 at hb
      unfold width at hp' ⊢
      rcases hb with h₃ | h₄
      · refine ⟨p + 5, p + 4, by omega, by omega, by omega, by omega, ?_, ?_,
          .inr (by omega), .inl (.inr (.inr (.inr ⟨hp, .inr (.inl ⟨h₃, rfl⟩)⟩))),
          .inr (.inr (.inr (.inr ⟨by omega, .inl ⟨by omega, rfl⟩⟩)))⟩ <;>
          simp only [lane, Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨p + 1, p + 2, by omega, by omega, by omega, by omega, ?_, ?_,
          .inl (by omega), .inl (.inr (.inr (.inr ⟨hp, .inl ⟨by omega, rfl⟩⟩))),
          .inl (.inr (.inr (.inr ⟨by omega, .inl ⟨by omega, rfl⟩⟩)))⟩ <;>
          simp only [lane, Bool.false_eq_true, ↓reduceIte] <;> omega
    have gq := free q hq lq
    have gz := free z hz lz
    exact bad ((h (by omega) hp' (by omega) hq' pq live gq).mpr
      ((h (by omega) hq' (by omega) hz' qz gq gz).mpr (held hz hz' pin gz)))
  intro p hp hp' good
  by_cases h₁ : p = 1
  · subst p; exact start good
  by_cases h₂ : p = 2
  · subst p; exact stop good
  have hp₃ : 3 ≤ p := by omega
  by_cases h₃ : p % 6 = 3 ∨ p % 6 = 4
  · exact top hp₃ hp' good h₃
  by_cases h₄ : p % 6 = 0 ∨ p % 6 = 1
  · exact held hp₃ hp' h₄ good
  by_contra bad
  have free := clear (b := true) ⟨hp, hp'⟩ good bad (not_or.mp h₃)
  obtain ⟨q, hq, hq', lq, pq⟩ : ∃ q, 3 ≤ q ∧ q < width k ∧ lane false q ∧ near k p q := by
    by_cases h₅ : p % 6 = 5
    · refine ⟨p - 1, by omega, by omega, .inr (by omega),
        .inr (.inr (.inr (.inr ⟨by omega, .inl ⟨by omega, by omega⟩⟩)))⟩
    · refine ⟨p - 5, by omega, by omega, .inl (by omega),
        .inr (.inr (.inr (.inr ⟨by omega, .inr (.inl ⟨by omega, by omega⟩)⟩)))⟩
  have gq := free q hq (fun h => not_or.mpr h lq)
  exact bad ((h hp hp' (by omega) hq' pq good gq).mpr (top hq hq' gq lq))

end Selector

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
