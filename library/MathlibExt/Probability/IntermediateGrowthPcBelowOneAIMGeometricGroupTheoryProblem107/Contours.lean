/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Bonds
import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Quotient
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Group

/-! # Closed contours detected by a height homomorphism -/

noncomputable section

open SimpleGraph MeasureTheory Finset Multiplicative
open MathlibExt.Probability.ProductBondPercolation
open scoped ENNReal

namespace MathlibExt.Probability.CayleyBonds

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι)

-- Instead of counting entire contours, we will count simple paths of inside endpoints
-- joining the two half-lines. Distinct inside endpoints certify distinct closed edges.
private def cut (U : Set G) := {x | x ∈ U ∧ ∃ y ∉ U, (mulCayley (Set.range P.val)).Adj x y}

private def near (x y : G) (r : ℕ) : Prop := P.wordLength (x⁻¹ * y) ≤ r

omit [Finite ι] in
private lemma near_symm {x y : G} {r : ℕ} (h : near P x y r) : near P y x r := by
  simpa [near] using (P.wordLength_inv (x⁻¹ * y)).le.trans h

omit [Finite ι] in
private lemma join {x y z : G} {r s : ℕ} (h : near P x y r) (h' : near P y z s) :
    near P x z (r + s) := by
  have he := (P.wordLength_mul_le (x⁻¹ * y) (y⁻¹ * z)).trans (Nat.add_le_add h h')
  rwa [mul_assoc, mul_inv_cancel_left] at he

omit [Finite ι] in
private lemma crossing {U : Set G} (x y : G) (h : ¬ (x ∈ U ↔ y ∈ U)) :
    ∃ z : cut P U, near P x z.val (P.wordLength (x⁻¹ * y)) := by
  classical
  obtain ⟨w, hw, he⟩ := P.exists_isGeodesic (x⁻¹ * y)
  rw [← he, hw.eq]
  rw [show y = x * P.wordProd w by rw [he, mul_inv_cancel_left]] at h
  clear he hw
  induction w generalizing x with
  | nil => simp at h
  | cons a w ih =>
    let s := P.wordProd [a]
    have hs : near P x (x * s) 1 := by
      rw [near, inv_mul_cancel_left]; exact P.wordLength_wordProd_le [a]
    rw [show a :: w = [a] ++ w by rfl, P.wordProd_append, ← mul_assoc] at h
    by_cases hx : x ∈ U ↔ x * s ∈ U
    · obtain ⟨z, hz⟩ := ih (x * s) (fun he => h (hx.trans he))
      exact ⟨z, by simpa [add_comm] using join P hs hz⟩
    · have ha := (step_iff P x (x * s)).mpr ⟨fun he => hx (by rw [← he]), hs⟩
      by_cases hu : x ∈ U
      · exact ⟨⟨x, hu, x*s, fun h' => hx (iff_of_true hu h'), ha⟩, by simp [near]⟩
      · have hu' : x * s ∈ U := by tauto
        exact ⟨⟨x*s, hu', x, hu, ha.symm⟩, hs.trans (by simp)⟩

private def touching (U : Set G) (r : ℕ) : SimpleGraph (cut P U) :=
  fromRel fun x y => near P x.val y.val (r + r)

section Heights

variable {H : Type} [Group H] (f : H →* Multiplicative ℤ) (t : H)

private def lev (x : H) := (f x).toAdd

private lemma lev_step (ht : f t = ofAdd 1) (x : H) (n : ℕ) :
    lev f (x * t ^ n) = lev f x + n := by simp [lev, ht, toAdd_pow]

-- Integrate only the selected vertical differences. At each horizontal edge, move its
-- endpoints up one layer and replace the lifted edge by a word in the kernel generators.
private lemma potential {κ : Type} [Finite κ] (Q : Group.Generators f.ker κ)
    (ht : f t = ofAdd 1) (u c : H → ℤ) (M : ℕ)
    (hu : ∀ x, M ≤ (lev f x).natAbs → u x = 0) (J : ℕ)
    (hj : ∀ s ∈ ball Q 1, ∃ a : f.ker, t⁻¹ * s.val * t = a.val ∧ Q.wordLength a ≤ J)
    (hc : ∀ x y z : H, (y = x ∨ (∃ s ∈ ball Q 1, y = x * s.val) ∨
        (∃ a : f.ker, Q.wordLength a ≤ J ∧ y = x * t * a.val)) →
      (z = y * t ∨ ∃ s ∈ ball Q 1, z = y * s.val) →
      c y * (u y - u z) = c x * (u y - u z)) :
    ∃ F : H → ℤ, (∀ x, F x - F (x * t) = c x * (u x - u (x * t))) ∧
      (∀ x, (∀ i : ℕ, u (x * t^i) = 0) → F x = 0) ∧
      ∀ x, ∀ s ∈ ball Q 1, F x - F (x * s.val) = c x * (u x - u (x*s.val)) := by
  let m := fun x => ((M : ℤ) - lev f x).toNat
  let d := fun x => c x * (u x - u (x * t))
  let F := fun x => ∑ i ∈ range (m x), d (x * t^i)
  have hs (x : H) : lev f (x * t) = lev f x + 1 := by simp [lev, ht]
  have hk (x : H) (s : f.ker) : lev f (x * s.val) = lev f x := by
    simp [lev, show f s.val = 1 from s.property]
  have hz (x : H) (h : ∀ i : ℕ, u (x * t^i) = 0) : F x = 0 := by
    apply sum_eq_zero
    intro i _
    simp only [d, mul_assoc, ← pow_succ, h, sub_zero, mul_zero]
  have hv (x : H) : F x - F (x * t) = d x := by
    by_cases h : M ≤ lev f x
    · have h1 : m x = 0 := by unfold m; omega
      have h2 : m (x * t) = 0 := by unfold m; rw [hs]; omega
      simp [F, h1, h2, d, hu x (by omega), hu (x * t) (by rw [hs]; omega)]
    · have he : m x = m (x * t) + 1 := by unfold m; rw [hs]; omega
      unfold F
      rw [he, sum_range_succ']
      simp [pow_succ', mul_assoc]
  refine ⟨F, hv, hz, ?_⟩
  suffices ∀ n : ℕ, ∀ x, m x ≤ n → ∀ s ∈ ball Q 1,
      F x - F (x * s.val) = c x * (u x - u (x * s.val)) from fun x => this (m x) x le_rfl
  intro n
  induction n with
  | zero =>
    intro x hm s _
    unfold m at hm
    have he (y : H) (hy : lev f y = lev f x) : F y = 0 :=
      hz y fun i => hu _ (by rw [lev_step f t ht]; omega)
    rw [he x rfl, he _ (hk x s), hu x (by omega), hu _ (by rw [hk]; omega)]
    ring
  | succ n ih =>
    intro x hm s hmem
    obtain ⟨a, ha, hlen⟩ := hj s hmem
    have horiz (w : List (κ × Bool)) (hw : w.length ≤ J) :
        F (x * t) - F (x*t * (Q.wordProd w).val) =
          c x * (u (x * t) - u (x*t * (Q.wordProd w).val)) := by
      induction w using List.reverseRecOn with
      | nil => simp
      | append_singleton w b ihw =>
        let y := x * t * (Q.wordProd w).val
        let z := Q.wordProd [b]
        have hb : z ∈ ball Q 1 := (mem_ball Q).mpr (Q.wordLength_wordProd_le [b])
        have hw' : w.length ≤ J := (List.prefix_append w [b]).length_le.trans hw
        have hm' : m y ≤ n := by
          unfold m at hm ⊢
          rw [hk, hs]; omega
        have ht' := ih y hm' z hb
        rw [hc x y (y * z.val) (Or.inr (Or.inr ⟨_, (Q.wordLength_wordProd_le w).trans hw', rfl⟩))
          (Or.inr ⟨z, hb, rfl⟩)] at ht'
        rw [Q.wordProd_append, Subgroup.coe_mul, ← mul_assoc]
        change F (x * t) - F (y*z.val) = c x * (u (x * t) - u (y*z.val))
        linarith [show F (x * t) - F y = c x * (u (x * t) - u y) from ihw hw']
    obtain ⟨w, hw, he⟩ := (Q.wordLength_le_iff a).mp hlen
    have htop := horiz w hw
    rw [he, ← ha, show x*t * (t⁻¹ * s.val * t) = x * s.val * t by group] at htop
    have hright := hv (x*s.val)
    unfold d at hright
    rw [hc _ _ _ (Or.inr (Or.inl ⟨s, hmem, rfl⟩)) (Or.inl rfl)] at hright
    have hleft := hv x
    unfold d at hleft
    linarith

-- The integrated difference vanishes below the boundary. At that height it is
-- constant along the kernel, and some vertical line misses the finite set entirely.
private lemma both_rays [Infinite f.ker] {κ : Type} [Finite κ]
    (Q : Group.Generators f.ker κ) (ht : f t = ofAdd 1) (u c F : H → ℤ)
    (h1 : u 1 = 1) (hu : {x | u x ≠ 0}.Finite)
    (hv : ∀ x, F x - F (x * t) = c x * (u x - u (x * t)))
    (hz : ∀ x, (∀ i : ℕ, u (x * t^i) = 0) → F x = 0)
    (hh : ∀ x, ∀ s ∈ ball Q 1, F x - F (x * s.val) = c x * (u x - u (x*s.val)))
    (hp : ∀ i : ℕ, u (t^i) ≠ u (t^i*t) → c (t^i) = 1) :
    ∃ j : ℤ, j < 0 ∧ u (t^j) ≠ u (t^j*t) ∧ c (t^j) ≠ 0 := by
  classical
  obtain ⟨M, hm⟩ := (hu.image (fun x => (lev f x).natAbs)).bddAbove
  have hl (j : ℤ) : lev f (t^j) = j := by
    rw [lev, map_zpow, ht, ← ofAdd_zsmul, toAdd_ofAdd, zsmul_eq_mul, mul_one, Int.cast_id]
  have hout (x) (hx : M < (lev f x).natAbs) : u x = 0 := by
    by_contra hn
    exact hx.not_ge (hm ⟨x, hn, rfl⟩)
  have he (i : ℕ) : F (t^i) - u (t^i) = F 1 - u 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have h := hv (t^i)
      by_cases hi : u (t^i) = u (t^i*t)
      · rw [hi, sub_self, mul_zero] at h; linarith
      · rw [hp i hi] at h; linarith
  have hF : F 1 = 1 := by
    have htop (i : ℕ) : u (t^(M+1) * t^i) = 0 := by
      apply hout
      rw [← pow_add, ← zpow_natCast, hl]; omega
    have := he (M+1)
    rw [hz _ htop, show u (t^(M+1)) = 0 from by simpa using htop 0, h1] at this
    omega
  by_contra! hn
  have hf (n : ℕ) : F (t ^ (-(n : ℤ))) = 1 := by
    induction n with
    | zero => simpa using hF
    | succ n ih =>
      let j : ℤ := -((n+1 : ℕ) : ℤ)
      have he' : t^j * t = t^(-(n:ℤ)) := by rw [← zpow_add_one]; congr 1; unfold j; omega
      have he'' := hv (t^j)
      have hd : c (t^j) * (u (t^j) - u (t^j*t)) = 0 := by
        by_cases h : u (t^j) = u (t^j*t)
        · rw [h, sub_self, mul_zero]
        · rw [hn j (by unfold j; omega) h, zero_mul]
      rw [hd, he', ih] at he''
      exact sub_eq_zero.mp he''
  let x := t ^ (-((M+1 : ℕ) : ℤ))
  have hk (s : f.ker) : u (x * s.val) = 0 := by
    apply hout
    have h : lev f (x * s.val) = lev f x := by simp [lev, show f s.val = 1 from s.property]
    rw [h, hl]; omega
  have hconst (s : f.ker) : F (x * s.val) = 1 := by
    obtain ⟨w, rfl⟩ := Q.wordProd_surjective s
    induction w using List.reverseRecOn with
    | nil => rw [Q.wordProd_nil, Subgroup.coe_one, mul_one]; exact hf (M+1)
    | append_singleton w b ih =>
      have h := hh (x * (Q.wordProd w).val) (Q.wordProd [b])
        ((mem_ball Q).mpr (Q.wordLength_wordProd_le [b]))
      rw [ih, hk, mul_assoc, ← Subgroup.coe_mul, hk, sub_zero, mul_zero] at h
      rw [Q.wordProd_append]; exact (sub_eq_zero.mp h).symm
  let proj := fun y => x⁻¹ * y * t ^ (lev f x - lev f y)
  have hfin := (hu.image proj).preimage f.ker.subtype_injective.injOn
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset hfin.toFinset
  have hzero : F (x * s.val) = 0 := by
    apply hz
    intro i
    by_contra hu'
    apply hs
    refine hfin.mem_toFinset.mpr ⟨_, hu', ?_⟩
    have h : lev f (x * s.val) = lev f x := by simp [lev, show f s.val = 1 from s.property]
    dsimp only [proj]
    rw [lev_step f t ht, h, sub_add_cancel_left, zpow_neg, zpow_natCast, mul_assoc,
      mul_inv_cancel_right, inv_mul_cancel_left]
    rfl
  exact one_ne_zero ((hconst s).symm.trans hzero)

end Heights

-- The generator paths and all the conjugacy loops have a common radius.
omit [Finite ι] in
private theorem contour (H : Subgroup G) (f : H →* Multiplicative ℤ) [Group.FG f.ker]
    [Infinite f.ker] (t : H) (ht : f t = ofAdd 1) :
    ∃ R : ℕ, ∀ U : Set G, U.Finite → 1 ∈ U → ∃ i : ℕ, ∃ j : ℤ, j < 0 ∧
      ∃ a b : cut P U, near P (t.val ^ i) a.val R ∧ near P (t.val ^ j) b.val R ∧
        (touching P U R).Reachable a b := by
  classical
  obtain ⟨n, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG f.ker)
  let conj (s : f.ker) : f.ker := ⟨t⁻¹ * s.val * t, by
    simp [MonoidHom.mem_ker, show f s.val = 1 from s.property]⟩
  let J := (ball Q 1).sup (fun s => Q.wordLength (conj s))
  let K := (ball Q (J+1)).sup (fun a => P.wordLength a.val.val)
  let L := P.wordLength t.val + K
  have hb (s : f.ker) (hs : Q.wordLength s ≤ J+1) : P.wordLength s.val.val ≤ K :=
    le_sup (f := fun a : f.ker => P.wordLength a.val.val) ((mem_ball Q).mpr hs)
  let R := L + L
  refine ⟨R, ?_⟩
  intro U hu h1
  let V := cut P U
  let u : H → ℤ := fun x => if x.val ∈ U then 1 else 0
  let marked (x : H) := ∃ i : ℕ, ∃ a b : V, near P (t.val ^ i) a.val R ∧
    near P x.val b.val R ∧ (touching P U R).Reachable a b
  let c : H → ℤ := fun x => if marked x then 1 else 0
  have hmark {x : H} {z : V} (hz : near P x.val z.val R) : marked x ↔
      ∃ i : ℕ, ∃ a : V, near P (t.val ^ i) a.val R ∧ (touching P U R).Reachable a z := by
    constructor
    · rintro ⟨i, a, b, ha, hb', hab⟩
      refine ⟨i, a, ha, hab.trans ?_⟩
      by_cases h : b = z
      · rw [h]
      · exact Adj.reachable ((fromRel_adj _ _ _).mpr ⟨h, Or.inl (join P (near_symm P hb') hz)⟩)
    · rintro ⟨i, a, ha, haz⟩
      exact ⟨i, a, z, ha, hz, haz⟩
  have hbound {y z : H} (h : z = y * t ∨ ∃ s ∈ ball Q 1, z = y * s.val) : near P y.val z.val L := by
    rcases h with rfl | ⟨s, hs, rfl⟩ <;> rw [near, Subgroup.coe_mul, inv_mul_cancel_left]
    · exact Nat.le_add_right _ _
    · exact (hb s (((mem_ball Q).mp hs).trans (by omega))).trans (Nat.le_add_left _ _)
  have hw (y z : H) (hyz : near P y.val z.val L) (h : u y ≠ u z) :
      ∃ b : V, near P y.val b.val L := by
    obtain ⟨b, h'⟩ := crossing P (U := U) y.val z.val (fun he => h (by simp [u, he]))
    exact ⟨b, le_trans h' hyz⟩
  have huf : {x | u x ≠ 0}.Finite :=
    (hu.preimage H.subtype_injective.injOn).subset fun x hx =>
      show x.val ∈ U from by simpa [u] using hx
  obtain ⟨M, hm⟩ := (huf.image (fun x => (lev f x).natAbs)).bddAbove
  obtain ⟨F, hv, hz, hh⟩ := potential f t Q ht u c (M+1)
    (fun x hx => by by_contra hn; exact Nat.not_succ_le_self M (hx.trans (hm ⟨x, hn, rfl⟩))) J
    (fun s hs => ⟨conj s, rfl, le_sup (f := fun s => Q.wordLength (conj s)) hs⟩) (by
      intro x y z hy hyz
      by_cases he : u y = u z
      · simp [he]
      obtain ⟨b, hb'⟩ := hw y z (hbound hyz) he
      have hxy : near P x.val y.val L := by
        rcases hy with rfl | ⟨s, hs, rfl⟩ | ⟨a, ha, rfl⟩
        · simp [near]
        · exact hbound (Or.inr ⟨s, hs, rfl⟩)
        · simp only [near, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]
          exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add_left (hb a (by omega)) _)
      have hmb : near P y.val b.val R := le_trans hb' (Nat.le_add_right _ _)
      simp only [c, hmark hmb, hmark (join P hxy hb')])
  have hp (i : ℕ) (hi : u (t^i) ≠ u (t^i*t)) : c (t^i) = 1 := by
    obtain ⟨b, hb'⟩ := hw _ _ (hbound (Or.inl rfl)) hi
    have hm' : near P (t^i).val b.val R := le_trans hb' (Nat.le_add_right _ _)
    exact ite_eq_left ⟨i, b, b, by simpa using hm', hm', .rfl⟩
  obtain ⟨j, hj, _, hc⟩ := both_rays f t Q ht u c F (by simp [u, h1]) huf hv hz hh hp
  have hmt : marked (t^j) := by by_contra he; exact hc (ite_eq_right he)
  obtain ⟨i, a, b, ha, hb', hab⟩ := hmt
  exact ⟨i, j, hj, a, b, ha, by simpa using hb', hab⟩

-- A finite-index subgroup is coarsely dense. Extend the height using bounded
-- representatives, so even the steps of the boundary path outside the subgroup cost O(1).
private lemma extend_height (H : Subgroup G) [H.FiniteIndex] (f : H →* Multiplicative ℤ)
    (R : ℕ) : ∃ (l : G → ℤ) (M : ℕ), (∀ x : H, l x = lev f x) ∧
      ∀ x y, near P x y R → l x ≤ l y + M := by
  classical
  obtain ⟨K, hk⟩ := (Set.finite_range fun q : G ⧸ H => P.wordLength q.out).bddAbove
  have aux (g : G) : ∃ a : H, near P g a.val K ∧ (g ∈ H → a.val = g) := by
    by_cases h : g ∈ H
    · exact ⟨⟨g, h⟩, by simp [near], fun _ => rfl⟩
    let q : G ⧸ H := QuotientGroup.mk (g⁻¹ : G)
    have hg : g * q.out ∈ H := by
      have h : (g⁻¹)⁻¹ * q.out ∈ H := QuotientGroup.eq.mp q.out_eq.symm
      rwa [inv_inv] at h
    refine ⟨⟨_, hg⟩, ?_, fun h' => (h h').elim⟩
    change P.wordLength (g⁻¹ * (g * q.out)) ≤ _
    rw [inv_mul_cancel_left]; exact hk ⟨q, rfl⟩
  choose a ha he using aux
  have hs := (ball P (K + (R + K))).finite_toSet.preimage H.subtype_injective.injOn
  obtain ⟨M, hm⟩ := (hs.image fun s => (lev f s).natAbs).bddAbove
  refine ⟨fun g => lev f (a g), M, fun x => congrArg (lev f) (Subtype.ext (he x x.property)), ?_⟩
  intro x y hxy
  have hne := join P (near_symm P (ha y)) (join P (near_symm P hxy) (ha x))
  have h : (lev f ((a y)⁻¹ * a x)).natAbs ≤ M :=
    hm ⟨(a y)⁻¹ * a x, (mem_ball P).mpr hne, rfl⟩
  simp only [lev, map_mul, map_inv, toAdd_mul, toAdd_inv] at h ⊢
  omega

omit [Finite ι] in
private lemma touch_near {U : Set G} {R : ℕ} {a b : cut P U} (h : (touching P U R).Adj a b) :
    near P a.val b.val (R + R) := by
  rcases ((fromRel_adj _ _ _).mp h).2 with h' | h'
  · exact h'
  · exact near_symm P h'

-- Encode a path by its successive displacements and the generator leading out at each site.
private def codes (r : ℕ) : ℕ → G → Finset (Finset (Sym2 G)) := by
  classical
  exact Nat.rec (fun _ => {∅}) (fun _ F x => (ball P r).biUnion fun a =>
    (ball P 1).biUnion fun b => (F (x * a)).image (insert s(x * a, x * a * b)))

private lemma code_count (r n : ℕ) (x : G) :
    (codes P r n x).card ≤ (P.growth r * P.growth 1) ^ n := by
  classical
  induction n generalizing x with
  | zero => simp [codes]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← card_ball P r, ← card_ball P 1]
    refine card_biUnion_le_card_mul _ _ _ fun a _ => card_biUnion_le_card_mul _ _ _ fun b _ =>
      card_image_le.trans ?_
    rw [card_ball, card_ball]
    exact ih (x * a)

open scoped Classical in
private lemma code_exists {U : Set G} (R : ℕ) {a b : cut P U} (w : (touching P U R).Walk a b)
    (g : cut P U → G) (hg : ∀ a, near P a.val (g a) 1) (x : G)
    (hx : near P x a.val (R + R)) :
    (w.support.toFinset.image fun u => s(u.val, g u)) ∈ codes P (R + R) (w.length + 1) x := by
  classical
  have step (a : cut P U) (x : G) (h : near P x a.val (R + R)) (n : ℕ)
      (A : Finset (Sym2 G)) (ha : A ∈ codes P (R + R) n a.val) :
      insert s(a.val, g a) A ∈ codes P (R + R) (n + 1) x := by
    apply mem_biUnion.mpr
    refine ⟨x⁻¹ * a.val, (mem_ball P).mpr h, mem_biUnion.mpr
      ⟨a.val⁻¹ * g a, (mem_ball P).mpr (hg a), mem_image.mpr ⟨A, ?_, ?_⟩⟩⟩
    · rw [mul_inv_cancel_left]; exact ha
    · simp
  induction w generalizing x with
  | @nil a =>
    simpa using step a x hx 0 ∅ (by simp [codes])
  | @cons u v z h w ih =>
    rw [Walk.support_cons, List.toFinset_cons, image_insert, Walk.length_cons]
    exact step u x hx _ _ (ih u.val (touch_near P h))

private def closed (A : Finset (Sym2 G)) : Set (Sym2 G → Bool) :=
  (A : Set (Sym2 G)).pi fun _ => {false}

private theorem witnesses (h : sparse P) (hn : ¬ P.HasPolynomialGrowth) :
    ∃ (K : ℕ) (S : ℕ → Finset (Finset (Sym2 G))),
      (∀ n : ℕ, (S n).card ≤ K ^ (n + 1) ∧ ∀ A ∈ S n, A.card = n + 1) ∧
      {ω | (gcluster (mulCayley (Set.range P.val)) ω 1).Finite} ⊆
        ⋃ n, ⋃ A ∈ S n, closed A := by
  classical
  obtain ⟨H, hi, f, hf, _, _⟩ := cyclic_quotient P h hn
  obtain ⟨t, ht⟩ := hf (ofAdd 1)
  obtain ⟨R, hc⟩ := contour P H f t ht
  obtain ⟨l, M, he, hl⟩ := extend_height P H f (R+R)
  let S (n : ℕ) := ((range ((n+2)*M)).biUnion (fun i =>
    codes P (R+R) (n+1) (t.val ^ i))).filter (fun A => A.card = n+1)
  let D := P.growth (R+R) * P.growth 1
  refine ⟨2 * M * D, S, ?_, ?_⟩
  · intro n
    refine ⟨(card_filter_le _ _).trans ((card_biUnion_le_card_mul _ _ (D ^ (n+1))
      (fun i _ => code_count P _ _ _)).trans ?_), fun A hA => (mem_filter.mp hA).2⟩
    rw [card_range, mul_pow (2 * M) D, mul_pow 2 M]
    have hn' : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hn' (Nat.le_self_pow (Nat.succ_ne_zero n) M))
  intro ω hu
  let U := gcluster (mulCayley (Set.range P.val)) ω 1
  obtain ⟨i, j, hj, a, b, ha, hb, hab⟩ := hc U hu (self_mem_gcluster _ _ _)
  obtain ⟨w, hw⟩ := hab.exists_isPath
  have climb {x y : cut P U} (p : (touching P U R).Walk x y) :
      l x.val ≤ l y.val + p.length * (M : ℤ) := by
    induction p with
    | nil => simp
    | @cons x y z hxy p ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [hl _ _ (touch_near P hxy)]
  have hlev (k : ℤ) : l (t.val ^ k) = k := by
    rw [← Subgroup.coe_zpow, he, lev, map_zpow, ht, ← ofAdd_zsmul, toAdd_ofAdd, zsmul_eq_mul,
      mul_one, Int.cast_id]
  have hint : i < (w.length + 2) * M := by
    have hl' := hl (t.val ^ i) a.val (le_trans ha (Nat.le_add_right _ _))
    have hr' := hl b.val (t.val ^ j) (le_trans (near_symm P hb) (Nat.le_add_right _ _))
    rw [← zpow_natCast, hlev] at hl'
    rw [hlev] at hr'
    zify
    linarith [climb w]
  choose g hg hg' using fun x : cut P U => x.property.2
  let e (x : cut P U) := s(x.val, g x)
  have inj : Function.Injective e := by
    intro x y hxy
    rcases Sym2.eq_iff.mp hxy with hxy | hxy
    · exact Subtype.ext hxy.1
    · exact (hg y (hxy.1 ▸ x.property.1)).elim
  let A := w.support.toFinset.image e
  have hA : A ∈ S w.length := by
    apply mem_filter.mpr
    refine ⟨mem_biUnion.mpr ⟨i, mem_range.mpr hint, code_exists P R w g
      (fun x => ((step_iff P _ _).mp (hg' x)).2) _ (le_trans ha (Nat.le_add_right _ _))⟩, ?_⟩
    rw [card_image_of_injective _ inj, List.toFinset_card_of_nodup hw.support_nodup,
      Walk.length_support]
  refine Set.mem_iUnion.mpr ⟨w.length, Set.mem_iUnion₂.mpr ⟨A, hA, ?_⟩⟩
  intro d hd
  obtain ⟨x, _, rfl⟩ := mem_image.mp hd
  change ω (e x) = false
  by_contra! hω
  have ho : ω s(x.val, g x) = true := Bool.eq_true_of_not_eq_false hω
  have hx : (openSubgraph (mulCayley (Set.range P.val)) ω).Adj x.val (g x) :=
    ⟨(fromEdgeSet_adj _).mpr ⟨ho, (hg' x).ne⟩, hg' x⟩
  exact hg x (Reachable.trans x.property.1 hx.reachable)

omit [Finite ι] in
private theorem peierls [Countable G] (K : ℕ) (S : ℕ → Finset (Finset (Sym2 G)))
    (hc : ∀ n, (S n).card ≤ K ^ (n + 1) ∧ ∀ A ∈ S n, A.card = n + 1)
    (hw : {ω | (gcluster (mulCayley (Set.range P.val)) ω 1).Finite} ⊆
      ⋃ n, ⋃ A ∈ S n, closed A) : criticalProb (mulCayley (Set.range P.val)) < 1 := by
  let q : ℝ := 1 / (4 * (K + 1 : ℝ))
  have hq : 0 < q := by unfold q; positivity
  have hq' : (K + 1 : ℝ) * q = 1 / 4 := by unfold q; field_simp
  have hK : 0 ≤ (K : ℝ) * q := by positivity
  let p := 1 - q
  have hp : 0 ≤ p := by unfold p; linarith
  have hp' : p < 1 := sub_lt_self _ hq
  let μ : Measure (Sym2 G → Bool) := gbernoulliLaw p hp hp'.le
  have : IsProbabilityMeasure μ := by unfold μ gbernoulliLaw; infer_instance
  have prob (A : Finset (Sym2 G)) : μ (closed A) = ENNReal.ofReal (q ^ A.card) := by
    unfold μ gbernoulliLaw closed
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), ENNReal.ofReal_pow hq.le]
    simp [ENNReal.coe_nnreal_eq, p]
  have bound (n : ℕ) : μ (⋃ A ∈ S n, closed A) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (n+1)) := by
    apply (measure_biUnion_finset_le (S n) closed).trans
    calc
      _ = ∑ _ ∈ S n, ENNReal.ofReal (q ^ (n+1)) := sum_congr rfl fun A hA => by
        rw [prob, (hc n).2 A hA]
      _ ≤ (K ^ (n+1) : ℕ) * ENNReal.ofReal (q ^ (n+1)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast (hc n).1) _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_pow,
          ← mul_pow]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hK (by linarith) _)
  have hs := (hasSum_nat_add_iff' 1).mpr
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 4) (by norm_num))
  have hlt : μ (⋃ n, ⋃ A ∈ S n, closed A) < 1 := by
    apply lt_of_le_of_lt ((measure_iUnion_le _).trans (tsum_le_tsum bound))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq,
      ENNReal.ofReal_lt_one]
    norm_num
  let F := mulCayley (Set.range P.val)
  have hpos : 0 < μ {ω | ∃ x, (gcluster F ω x).Infinite} := by
    by_contra! hz
    have sub : Set.univ ⊆ (⋃ n, ⋃ A ∈ S n, closed A) ∪ {ω | ∃ x, (gcluster F ω x).Infinite} := by
      intro ω _
      exact ((gcluster F ω 1).finite_or_infinite).elim (fun h => Or.inl (hw h))
        fun h => Or.inr ⟨1, h⟩
    have ht := (measure_mono (μ := μ) sub).trans (measure_union_le _ _)
    rw [measure_univ, nonpos_iff_eq_zero.mp hz, add_zero] at ht
    exact hlt.not_ge ht
  refine lt_of_le_of_lt (csInf_le ?_ (Set.mem_insert_of_mem _ ⟨hp, hp'.le, hpos⟩)) hp'
  refine ⟨0, ?_⟩
  rintro r (rfl | ⟨hr, _⟩)
  · exact zero_le_one
  · exact hr

public theorem slow_percolation [Countable G] (h : sparse P) (hn : ¬ P.HasPolynomialGrowth) :
    criticalProb (mulCayley (Set.range P.val)) < 1 := by
  obtain ⟨K, S, hc, hw⟩ := witnesses P h hn
  exact peierls P K S hc hw

end MathlibExt.Probability.CayleyBonds
