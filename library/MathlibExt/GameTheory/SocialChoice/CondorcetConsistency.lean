/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import MathlibExt.GameTheory.SocialChoice.VotingRules
set_option autoImplicit false
namespace MathlibExt.GameTheory.SocialChoice
open Classical
open MathlibExt.Order
open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open scoped BigOperators
@[expose] public section

private theorem winners_eq_singleton_of_forall_lt {Alt : Type*} [Fintype Alt]
    [DecidableEq Alt] (s : Alt → ℤ) (a : Alt)
    (h : ∀ b, b ≠ a → s b < s a) : winners s = {a} := by
  ext x
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  grind

private theorem copelandScore_lt_of_isCondorcetWinner {Alt Voter : Type*}
    [Fintype Alt] [Fintype Voter] (P : Profile Alt Voter)
    {a : Alt} (ha : IsCondorcetWinner P a) (x : Alt) (hx : x ≠ a) :
    copelandScore P x < copelandScore P a := by
  classical
  have hnot : ∀ b, ¬ CondorcetCycle.MajorityPrefers P b a := by
    intro b h
    by_cases hb : b = a
    · subst b
      exact not_majority_both P a a h h
    exact not_majority_both P a b (ha b hb) h
  -- `a` beats everyone `x` beats, and `x` loses to `a` while `a` has no losses.
  have hwins : (Finset.univ.filter fun b => CondorcetCycle.MajorityPrefers P x b).card ≤
      (Finset.univ.filter fun b => CondorcetCycle.MajorityPrefers P a b).card := by
    apply Finset.card_le_card
    apply Finset.monotone_filter_right
    intro b _ hxb
    exact ha b (fun e => hnot x (e ▸ hxb))
  have hzero : (Finset.univ.filter fun b => CondorcetCycle.MajorityPrefers P b a).card = 0 :=
    Finset.card_filter_eq_zero_iff.mpr fun b _ => hnot b
  have hpos : 0 < (Finset.univ.filter fun b => CondorcetCycle.MajorityPrefers P b x).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha x hx⟩⟩
  unfold copelandScore
  omega

private theorem maximinScore_lt_of_isCondorcetWinner {Alt Voter : Type*}
    [Fintype Alt] [Fintype Voter] [DecidableEq Alt] [Nontrivial Alt]
    (P : Profile Alt Voter) {a : Alt} (ha : IsCondorcetWinner P a) (b : Alt)
    (hb : b ≠ a) :
    maximinScore P b < maximinScore P a := by
  have hpos : 0 < maximinScore P a := by
    have hmem : maximinScore P a ∈
        (Finset.univ.erase a).image (netPreference P a) :=
      Finset.min'_mem _ _
    obtain ⟨c, hc_mem, hc_eq⟩ := Finset.mem_image.mp hmem
    have hc_ne : c ≠ a := (Finset.mem_erase.mp hc_mem).1
    rw [← hc_eq]
    exact (majorityPrefers_iff_netPreference_pos _ _ _).mp (ha c hc_ne)
  have hneg : maximinScore P b < 0 := by
    have ha_mem : a ∈ Finset.univ.erase b :=
      Finset.mem_erase.mpr ⟨Ne.symm hb, Finset.mem_univ a⟩
    have hle : maximinScore P b ≤ netPreference P b a :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, ha_mem, rfl⟩)
    have hlt : netPreference P b a < 0 := by
      have h1 : (0 : ℤ) < netPreference P a b :=
        (majorityPrefers_iff_netPreference_pos _ _ _).mp (ha b hb)
      have h2 : netPreference P b a = -netPreference P a b :=
        netPreference_antisymm P b a
      omega
    omega
  omega
/-- Margin formulation of being a Condorcet winner. -/
theorem isCondorcetWinner_iff {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] (P : Profile Alt Voter) (a : Alt) :
    IsCondorcetWinner P a ↔ ∀ b ≠ a, 0 < netPreference P a b := by
  simp only [IsCondorcetWinner, majorityPrefers_iff_netPreference_pos]
/-- **Copeland is Condorcet-consistent**: the Condorcet winner is the
unique Copeland winner. -/
theorem winners_copelandScore_of_isCondorcetWinner {Alt Voter : Type*}
    [Fintype Alt] [Fintype Voter] [DecidableEq Alt]
    (P : Profile Alt Voter) {a : Alt} (ha : IsCondorcetWinner P a) :
    winners (copelandScore P) = {a} := by
  exact winners_eq_singleton_of_forall_lt _ _
    (fun b hb => copelandScore_lt_of_isCondorcetWinner P ha b hb)
/-- **Maximin is Condorcet-consistent**: the Condorcet winner is the
unique maximin winner. -/
theorem winners_maximinScore_of_isCondorcetWinner {Alt Voter : Type*}
    [Fintype Alt] [Fintype Voter] [DecidableEq Alt] [Nontrivial Alt]
    (P : Profile Alt Voter) {a : Alt} (ha : IsCondorcetWinner P a) :
    winners (maximinScore P) = {a} := by
  exact winners_eq_singleton_of_forall_lt _ _
    (fun b hb => maximinScore_lt_of_isCondorcetWinner P ha b hb)
/-- **Kemeny is Condorcet-consistent**: every Kemeny ranking puts the
Condorcet winner on top (strictly above every other alternative: `r.lt a b`
reads "`a` is ranked above `b`" in the provider's convention). -/
theorem isKemenyRanking_top_of_isCondorcetWinner {Alt Voter : Type*}
    [Fintype Alt] [Fintype Voter] (P : Profile Alt Voter) {a : Alt}
    (ha : IsCondorcetWinner P a) {r : MathlibExt.Order.StrictTotalOrder Alt}
    (hr : IsKemenyRanking P r) (b : Alt) (hb : b ≠ a) :
    r.lt a b := by
  classical
  by_contra hcon
  have hba : r.lt b a := (r.total hb.symm).resolve_left hcon
  -- (K0) Alternatives ranked above `a`, and one maximizing `rankAbove`.
  let S := Finset.univ.filter (fun x => r.lt x a)
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba⟩
  obtain ⟨c, hcS, hcmax⟩ := Finset.exists_max_image S (rankAbove r) ⟨b, hbS⟩
  have hca_lt : r.lt c a := (Finset.mem_filter.mp hcS).2
  have hca : c ≠ a := by
    intro hcon2
    rw [hcon2] at hca_lt
    exact r.irrefl a hca_lt
  have hac : a ≠ c := Ne.symm hca
  have hnca : ¬ r.lt a c := fun h => r.irrefl a (r.trans h hca_lt)
  have hadj : ∀ x, r.lt c x → r.lt x a → False := by
    intro x hcx hxa
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxa⟩
    have hsub : Finset.univ.filter (fun y => r.lt y c) ⊆
        Finset.univ.filter (fun y => r.lt y x) :=
      Finset.monotone_filter_right _ fun _ _ hyc => r.trans hyc hcx
    have hlt : rankAbove r c < rankAbove r x :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcx⟩,
          fun hc => r.irrefl c (Finset.mem_filter.mp hc).2⟩)
    exact (hcmax x hxS).not_gt hlt
  have hpair : (a, c) ≠ (c, a) := fun h => hac (congrArg Prod.fst h)
  -- The order obtained by swapping `a` and `c`.
  let s : MathlibExt.Order.StrictTotalOrder Alt :=
    { lt := fun x y => r.lt (Equiv.swap a c x) (Equiv.swap a c y),
      irrefl := fun _ => r.irrefl _,
      trans := fun {_ _ _} => r.trans,
      total := fun {_ _} h => r.total ((Equiv.swap a c).injective.ne h) }
  -- (K1) The swapped pair flips.
  have hsac : s.lt a c := by simpa [s] using hca_lt
  have hnca_s : ¬ s.lt c a := by simpa [s] using hnca
  -- (K2) Off the swapped pair, `s` agrees with `r`.
  have hK2 : ∀ x y, (x, y) ≠ (a, c) → (x, y) ≠ (c, a) →
      (s.lt x y ↔ r.lt x y) := by
    have below (y : Alt) (hy : y ≠ a) : r.lt c y ↔ r.lt a y :=
      ⟨fun h => (r.total hy.symm).resolve_right (hadj y h), fun h => r.trans hca_lt h⟩
    have above (x : Alt) (hx : x ≠ c) : r.lt x c ↔ r.lt x a :=
      ⟨fun h => r.trans h hca_lt, fun h => (r.total hx).resolve_right (fun h' => hadj x h' h)⟩
    intro x y h1 h2
    by_cases hxy : x = y
    · subst y
      exact iff_of_false (s.irrefl x) (r.irrefl x)
    by_cases hxa : x = a
    · subst x
      have hyc : y ≠ c := fun h => h1 (by rw [h])
      simpa only [s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxy) hyc]
        using below y (Ne.symm hxy)
    by_cases hxc : x = c
    · subst x
      have hya : y ≠ a := fun h => h2 (by rw [h])
      simpa only [s, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya (Ne.symm hxy)]
        using (below y hya).symm
    by_cases hya : y = a
    · subst y
      simpa only [s, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxa hxc]
        using above x hxc
    by_cases hyc : y = c
    · subst y
      simpa only [s, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa hxc]
        using (above x hxc).symm
    simp only [s, Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hya hyc]
  -- (K3) Per-voter Kendall-tau difference.
  have hK3 : ∀ u : MathlibExt.Order.StrictTotalOrder Alt,
      (kendallTau u r : ℤ) - (kendallTau u s : ℤ) =
      (if u.lt a c then (1:ℤ) else 0) - (if u.lt c a then (1:ℤ) else 0) := by
    intro u
    simp only [kendallTau, Finset.natCast_card_filter]
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_add_of_mem (a, c) (c, a) (by simp) (by simp) hpair]
    · simp [hca_lt, hnca_s, hnca, hsac, sub_eq_add_neg]
    · rintro ⟨x, y⟩ _ ⟨h1, h2⟩
      have hyx := hK2 y x (fun e => h2 (congrArg Prod.swap e))
        (fun e => h1 (congrArg Prod.swap e))
      simp only [hyx, sub_self]
  -- (K4) Summing over voters gives the net preference.
  have hK4 : (kemenyScore P r : ℤ) - (kemenyScore P s : ℤ) =
      netPreference P a c := by
    unfold kemenyScore netPreference
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp only [hK3, Finset.sum_sub_distrib, Finset.sum_boole]
  -- (K5) The Condorcet winner's positive margin contradicts minimality.
  have hpos : 0 < netPreference P a c :=
    (majorityPrefers_iff_netPreference_pos P a c).mp (ha c hca)
  have hle : kemenyScore P r ≤ kemenyScore P s := hr s
  omega
/-- **Dodgson is Condorcet-consistent**: the Condorcet winner has Dodgson
score `0`, and every other alternative has positive Dodgson score. -/
theorem dodgsonScore_eq_zero_iff {Alt Voter : Type*} [Fintype Alt]
    [Fintype Voter] [DecidableEq Alt] [Nonempty Voter]
    (P : Profile Alt Voter) (a : Alt) :
    dodgsonScore P a = 0 ↔ IsCondorcetWinner P a := by
  obtain ⟨Q₀, hQ₀⟩ := exists_isCondorcetWinner (Voter := Voter) a
  have : Nonempty {Q : Profile Alt Voter // IsCondorcetWinner Q a} := ⟨⟨Q₀, hQ₀⟩⟩
  rw [dodgsonScore, ciInf_eq_iff]
  constructor
  · rintro ⟨⟨Q, hdist⟩, _⟩
    rw [profileDist, Finset.sum_eq_zero_iff] at hdist
    have hPQ : P = Q.1 := funext fun i =>
      kendallTau_eq_zero_iff.mp (hdist i (Finset.mem_univ i))
    rw [hPQ]
    exact Q.2
  · intro ha
    exact ⟨⟨⟨P, ha⟩, by simp [profileDist, kendallTau_self]⟩, fun _ => Nat.zero_le _⟩
/-- Rank key for the ballot `0` above `1` above `2`. -/
private def bordaRankA : Fin 3 → ℕ := fun x => x.val
/-- Rank key for the ballot `1` above `2` above `0`. -/
private def bordaRankB : Fin 3 → ℕ :=
  fun x => if x = 1 then 0 else if x = 2 then 1 else 2
/-- The ballot ranking `0` above `1` above `2`, best first. -/
private def bordaOrderA : MathlibExt.Order.StrictTotalOrder (Fin 3) where
  lt := fun x y => bordaRankA x < bordaRankA y
  irrefl := fun x => lt_irrefl _
  trans := fun {x y z} h1 h2 => lt_trans h1 h2
  total := fun {x y} h => by
    have hne : bordaRankA x ≠ bordaRankA y :=
      fun heq => h (Fin.ext heq)
    have htri := lt_or_gt_of_ne hne
    cases htri with
    | inl hlt => exact Or.inl hlt
    | inr hgt => exact Or.inr hgt
private theorem bordaOrderB_total : ∀ x y : Fin 3,
    x ≠ y → bordaRankB x < bordaRankB y ∨
      bordaRankB y < bordaRankB x := by
  decide
/-- The ballot ranking `1` above `2` above `0`, best first. -/
private def bordaOrderB : MathlibExt.Order.StrictTotalOrder (Fin 3) where
  lt := fun x y => bordaRankB x < bordaRankB y
  irrefl := fun _x => lt_irrefl _
  trans := fun {_x _y _z} h1 h2 => lt_trans h1 h2
  total := fun {x y} h => bordaOrderB_total x y h
/-- Five-voter, three-alternative witness profile: voters `0, 1, 2`
rank `0` above `1` above `2`; voters `3, 4` rank `1` above `2` above
`0`. Alternative `0` is the Condorcet winner (margins `3` to `2`), but
the Borda scores are `6, 7, 2`. -/
private def bordaWitness : Profile (Fin 3) (Fin 5) :=
  fun i => if i.val < 3 then bordaOrderA else bordaOrderB
private theorem bw_eq_orderA (i : Fin 5) (h : i.val < 3) :
    bordaWitness i = bordaOrderA := by
  unfold bordaWitness
  rw [ite_eq_left h]
private theorem bw_eq_orderB (i : Fin 5) (h : ¬ i.val < 3) :
    bordaWitness i = bordaOrderB := by
  unfold bordaWitness
  rw [ite_eq_right h]
private theorem bw_lt_01 (i : Fin 5) :
    (bordaWitness i).lt 0 1 ↔ i.val < 3 := by
  by_cases h : i.val < 3
  · rw [bw_eq_orderA i h]
    show (0 : Fin 3).val < (1 : Fin 3).val ↔ i.val < 3
    exact iff_of_true (by decide) h
  · rw [bw_eq_orderB i h]
    show bordaRankB 0 < bordaRankB 1 ↔ i.val < 3
    exact iff_of_false (by decide) h
private theorem bw_lt_10 (i : Fin 5) :
    (bordaWitness i).lt 1 0 ↔ ¬ i.val < 3 := by
  by_cases h : i.val < 3
  · rw [bw_eq_orderA i h]
    show (1 : Fin 3).val < (0 : Fin 3).val ↔ ¬ i.val < 3
    exact iff_of_false (by decide) (not_not_intro h)
  · rw [bw_eq_orderB i h]
    show bordaRankB 1 < bordaRankB 0 ↔ ¬ i.val < 3
    exact iff_of_true (by decide) h
private theorem bw_lt_02 (i : Fin 5) :
    (bordaWitness i).lt 0 2 ↔ i.val < 3 := by
  by_cases h : i.val < 3
  · rw [bw_eq_orderA i h]
    show (0 : Fin 3).val < (2 : Fin 3).val ↔ i.val < 3
    exact iff_of_true (by decide) h
  · rw [bw_eq_orderB i h]
    show bordaRankB 0 < bordaRankB 2 ↔ i.val < 3
    exact iff_of_false (by decide) h
private theorem bw_lt_20 (i : Fin 5) :
    (bordaWitness i).lt 2 0 ↔ ¬ i.val < 3 := by
  by_cases h : i.val < 3
  · rw [bw_eq_orderA i h]
    show (2 : Fin 3).val < (0 : Fin 3).val ↔ ¬ i.val < 3
    exact iff_of_false (by decide) (not_not_intro h)
  · rw [bw_eq_orderB i h]
    show bordaRankB 2 < bordaRankB 0 ↔ ¬ i.val < 3
    exact iff_of_true (by decide) h
private theorem bw_filter_lt_01 :
    Finset.univ.filter (fun i : Fin 5 => (bordaWitness i).lt 0 1)
      = {0, 1, 2} := by
  have hcongr : Finset.univ.filter
        (fun i : Fin 5 => (bordaWitness i).lt 0 1)
      = Finset.univ.filter (fun i : Fin 5 => i.val < 3) :=
    Finset.filter_congr (fun i _ => bw_lt_01 i)
  rw [hcongr]
  decide
private theorem bw_filter_lt_10 :
    Finset.univ.filter (fun i : Fin 5 => (bordaWitness i).lt 1 0)
      = {3, 4} := by
  have hcongr : Finset.univ.filter
        (fun i : Fin 5 => (bordaWitness i).lt 1 0)
      = Finset.univ.filter (fun i : Fin 5 => ¬ i.val < 3) :=
    Finset.filter_congr (fun i _ => bw_lt_10 i)
  rw [hcongr]
  decide
private theorem bw_filter_lt_02 :
    Finset.univ.filter (fun i : Fin 5 => (bordaWitness i).lt 0 2)
      = {0, 1, 2} := by
  have hcongr : Finset.univ.filter
        (fun i : Fin 5 => (bordaWitness i).lt 0 2)
      = Finset.univ.filter (fun i : Fin 5 => i.val < 3) :=
    Finset.filter_congr (fun i _ => bw_lt_02 i)
  rw [hcongr]
  decide
private theorem bw_filter_lt_20 :
    Finset.univ.filter (fun i : Fin 5 => (bordaWitness i).lt 2 0)
      = {3, 4} := by
  have hcongr : Finset.univ.filter
        (fun i : Fin 5 => (bordaWitness i).lt 2 0)
      = Finset.univ.filter (fun i : Fin 5 => ¬ i.val < 3) :=
    Finset.filter_congr (fun i _ => bw_lt_20 i)
  rw [hcongr]
  decide
private theorem bw_card_lt_01 :
    (Finset.univ.filter (fun i : Fin 5 => (bordaWitness i).lt 0 1)).card
      = 3 := by
  rw [bw_filter_lt_01]
  decide
private theorem bw_card_lt_10 :
    (Finset.univ.filter (fun i : Fin 5 => (bordaWitness i).lt 1 0)).card
      = 2 := by
  rw [bw_filter_lt_10]
  decide
private theorem bw_card_lt_02 :
    (Finset.univ.filter (fun i : Fin 5 => (bordaWitness i).lt 0 2)).card
      = 3 := by
  rw [bw_filter_lt_02]
  decide
private theorem bw_card_lt_20 :
    (Finset.univ.filter (fun i : Fin 5 => (bordaWitness i).lt 2 0)).card
      = 2 := by
  rw [bw_filter_lt_20]
  decide
private theorem bw_majority_01 :
    CondorcetCycle.MajorityPrefers bordaWitness 0 1 := by
  rw [majorityPrefers_iff_netPreference_pos]
  simp only [netPreference]
  rw [bw_card_lt_01, bw_card_lt_10]
  decide
private theorem bw_majority_02 :
    CondorcetCycle.MajorityPrefers bordaWitness 0 2 := by
  rw [majorityPrefers_iff_netPreference_pos]
  simp only [netPreference]
  rw [bw_card_lt_02, bw_card_lt_20]
  decide
private theorem bw_isCondorcetWinner :
    IsCondorcetWinner bordaWitness 0 := by
  intro b hb
  have hb0 : b.val ≠ 0 :=
    fun h => hb (Fin.ext (by show b.val = (0 : Fin 3).val; rw [h]; rfl))
  have hv2 : b.val = 1 ∨ b.val = 2 := by
    have h3 := b.isLt
    omega
  cases hv2 with
  | inl h1 =>
    have hb1 : b = 1 :=
      Fin.ext (by show b.val = (1 : Fin 3).val; rw [h1]; rfl)
    rw [hb1]
    exact bw_majority_01
  | inr h2 =>
    have hb2 : b = 2 :=
      Fin.ext (by show b.val = (2 : Fin 3).val; rw [h2]; rfl)
    rw [hb2]
    exact bw_majority_02
private theorem bw_innerA0 :
    Finset.univ.filter (fun b : Fin 3 => bordaOrderA.lt 0 b)
      = {1, 2} := by
  have hcongr : Finset.univ.filter (fun b : Fin 3 => bordaOrderA.lt 0 b)
      = Finset.univ.filter (fun b : Fin 3 => (0 : Fin 3).val < b.val) :=
    Finset.filter_congr (fun b _ => Iff.rfl)
  rw [hcongr]
  decide
private theorem bw_innerB0 :
    Finset.univ.filter (fun b : Fin 3 => bordaOrderB.lt 0 b) = ∅ := by
  have hcongr : Finset.univ.filter (fun b : Fin 3 => bordaOrderB.lt 0 b)
      = Finset.univ.filter
        (fun b : Fin 3 => bordaRankB 0 < bordaRankB b) :=
    Finset.filter_congr (fun b _ => Iff.rfl)
  rw [hcongr]
  decide
private theorem bw_innerA1 :
    Finset.univ.filter (fun b : Fin 3 => bordaOrderA.lt 1 b)
      = {2} := by
  have hcongr : Finset.univ.filter (fun b : Fin 3 => bordaOrderA.lt 1 b)
      = Finset.univ.filter (fun b : Fin 3 => (1 : Fin 3).val < b.val) :=
    Finset.filter_congr (fun b _ => Iff.rfl)
  rw [hcongr]
  decide
private theorem bw_innerB1 :
    Finset.univ.filter (fun b : Fin 3 => bordaOrderB.lt 1 b)
      = {2, 0} := by
  have hcongr : Finset.univ.filter (fun b : Fin 3 => bordaOrderB.lt 1 b)
      = Finset.univ.filter
        (fun b : Fin 3 => bordaRankB 1 < bordaRankB b) :=
    Finset.filter_congr (fun b _ => Iff.rfl)
  rw [hcongr]
  decide
private theorem bw_per0 : ∀ i ∈ Finset.univ,
    (Finset.univ.filter (fun b : Fin 3 => (bordaWitness i).lt 0 b)).card =
      (if i.val < 3 then 2 else 0) := by
  intro i _
  by_cases h : i.val < 3
  · rw [ite_eq_left h, bw_eq_orderA i h, bw_innerA0]
    decide
  · rw [ite_eq_right h, bw_eq_orderB i h, bw_innerB0]
    exact Finset.card_empty
private theorem bw_per1 : ∀ i ∈ Finset.univ,
    (Finset.univ.filter (fun b : Fin 3 => (bordaWitness i).lt 1 b)).card =
      (if i.val < 3 then 1 else 2) := by
  intro i _
  by_cases h : i.val < 3
  · rw [ite_eq_left h, bw_eq_orderA i h, bw_innerA1]
    exact Finset.card_singleton 2
  · rw [ite_eq_right h, bw_eq_orderB i h, bw_innerB1]
    decide
private theorem bw_score_zero :
    bordaScore bordaWitness 0 = 6 := by
  simp only [bordaScore]
  rw [Finset.sum_congr rfl bw_per0]
  decide
private theorem bw_score_one :
    bordaScore bordaWitness 1 = 7 := by
  simp only [bordaScore]
  rw [Finset.sum_congr rfl bw_per1]
  decide
private theorem bw_zero_not_mem_winners :
    (0 : Fin 3) ∉ winners (fun a => (bordaScore bordaWitness a : ℤ)) := by
  intro hmem
  simp only [winners, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hle := hmem 1
  rw [bw_score_zero, bw_score_one] at hle
  exact absurd hle (by decide)
/-- **Borda is not Condorcet-consistent**: unlike Copeland, maximin,
Kemeny and Dodgson above, Borda can fail to elect the Condorcet winner.
In the explicit five-voter, three-alternative witness, three voters rank
`0` above `1` above `2` and two voters rank `1` above `2` above `0`;
alternative `0` is the Condorcet winner (pairwise margins `3` to `2`),
but the Borda scores are `6` for `0` and `7` for `1`, so `0` is not
a Borda winner at all. (Handbook of Computational Social Choice,
Chapter 2: Borda fails the Condorcet criterion.) -/
theorem exists_isCondorcetWinner_notMem_winners_bordaScore :
    ∃ (P : Profile (Fin 3) (Fin 5)) (a : Fin 3),
      IsCondorcetWinner P a ∧ a ∉ winners (fun x => (bordaScore P x : ℤ)) := by
  exact ⟨bordaWitness, 0, bw_isCondorcetWinner, bw_zero_not_mem_winners⟩
/-- The Borda winner set in the witness above is not the Condorcet
winner alone (corollary of non-membership). -/
theorem exists_isCondorcetWinner_winners_bordaScore_ne :
    ∃ (P : Profile (Fin 3) (Fin 5)) (a : Fin 3),
      IsCondorcetWinner P a ∧
        winners (fun x => (bordaScore P x : ℤ)) ≠ {a} := by
  obtain ⟨P, a, hCW, hnot⟩ :=
    exists_isCondorcetWinner_notMem_winners_bordaScore
  exact ⟨P, a, hCW,
    fun h => hnot (by rw [h]; exact Finset.mem_singleton_self a)⟩
end
end MathlibExt.GameTheory.SocialChoice
