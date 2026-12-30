/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite soluble groups as images of one-relator groups (Kourovka Notebook Problem 18.75)

Problem 18.75 of the Kourovka Notebook, posed by A. Yu. Olshanskii, asks whether for each finite
soluble group `G` some number `d` exists such that every one-relator group on `d` generators maps
onto `G`.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SemidirectProduct

namespace MathlibExt.GroupTheory.SolubleOneRelatorQuotientKourovka18Problem75Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 18.75 (A. Yu.
Olshanskii) (not read; unverified). UnsolvedMath record UM-00701504 (`KOU-18.75`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A group with `d` generators and one relation is `PresentedGroup {w}` for `w ∈ FreeGroup (Fin d)`.
-/

/-- **Finite soluble groups as images of one-relator groups (Kourovka 18.75).** The statement,
posed by A. Yu. Olshanskii, that every finite soluble group $G$ has a natural number $d$ such that
for every element $w$ of the free group on $x_1, \dots, x_d$ there is a surjective homomorphism
from the one-relator group $\langle x_1, \dots, x_d \mid w \rangle$ onto $G$. -/
@[expose] public def solubleGroupImageOfOneRelatorGroups : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∃ d : ℕ, ∀ w : FreeGroup (Fin d),
      ∃ f : PresentedGroup ({w} : Set (FreeGroup (Fin d))) →* G, Function.Surjective f

-- Induct on a maximal subgroup H missing some element a of a normal p-subgroup P.
-- After solving the relation in H, extra generators can be switched from 1 to a.
-- The indicator of the identity has bounded difference degree along P, so it cannot
-- vanish at every nonempty switch pattern while taking value 1 at the empty pattern.

open Subgroup

variable {G : Type} [Group G]

-- A Sylow subgroup of the last nontrivial derived subgroup is characteristic there.
private theorem exists_normal_pGroup (G : Type) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ (p : ℕ) (Q : Subgroup G), p.Prime ∧ Q.Normal ∧ IsPGroup p Q ∧ Q ≠ ⊥ := by
  classical
  have hs := Group.IsSolvable.solvable (G := G)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hs ≠ 0 from by
    intro h
    have := Nat.find_spec hs
    rw [h, Subgroup.derivedSeries_zero] at this
    exact top_ne_bot this)
  let D := Subgroup.derivedSeries G n
  have hD : D ≠ ⊥ := Nat.find_min hs (by omega : n < Nat.find hs)
  have hc : ⁅D, D⁆ = ⊥ := by
    simpa only [hn, Subgroup.derivedSeries_succ, D] using Nat.find_spec hs
  have : IsMulCommutative D := isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp hc y.2) x x.2)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.card_eq_one.mp hD)
  have : Fact p.Prime := ⟨hp⟩
  let S : Sylow p D := Classical.arbitrary _
  have : (S : Subgroup D).Characteristic := S.characteristic_of_normal inferInstance
  exact ⟨p, S.map D.subtype, hp, inferInstance, S.isPGroup.map _,
    mt ((S : Subgroup D).map_eq_bot_iff_of_injective D.subtype_injective).mp
      (S.ne_bot_of_dvd_card hd)⟩

-- Lift a normal p-subgroup modulo the Frattini subgroup. Its preimage is generated
-- by a Sylow subgroup and the Frattini subgroup, so Frattini's argument forces that
-- Sylow subgroup to be normal in the whole group.
private theorem exists_maximal_and_pGroup (G : Type) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ (p : ℕ) (P H : Subgroup G) (a : G), p.Prime ∧ P.Normal ∧ IsPGroup p P ∧
      IsCoatom H ∧ a ∈ P ∧ a ∉ H := by
  have : Nontrivial (G ⧸ frattini G) := QuotientGroup.nontrivial_iff.mpr fun h =>
    bot_ne_top (frattini_nongenerating (by rw [h, sup_top_eq]))
  obtain ⟨p, Q, hp, hQ, hq, hne⟩ := exists_normal_pGroup (G ⧸ frattini G)
  have : Fact p.Prime := ⟨hp⟩
  let π := QuotientGroup.mk' (frattini G)
  let N := Q.comap π
  let S : Sylow p N := Classical.arbitrary _
  let P := S.map N.subtype
  have him : P.map π = Q := by
    let T := S.mapSurjective (π.subgroupComap_surjective Q (QuotientGroup.mk'_surjective _))
    have ht : (T : Subgroup Q) = ⊤ :=
      T.maximal_isPGroup.eq_of_le (hq.to_subgroup ⊤) le_top
    unfold P
    rw [Subgroup.map_map]
    change ((S : Subgroup N).map (Q.subtype.comp (π.subgroupComap Q))) = Q
    rw [← Subgroup.map_map]
    change (T : Subgroup Q).map Q.subtype = Q
    rw [ht, Subgroup.map_top, Q.range_subtype]
  have hsup : P ⊔ frattini G = N := by
    rw [← QuotientGroup.ker_mk' (frattini G), ← Subgroup.comap_map_eq, him]
  have hn : P.Normal := by
    apply normalizer_eq_top_iff.mp
    apply frattini_nongenerating
    have h : normalizer (P : Set G) ⊔ N = ⊤ := S.normalizer_sup_eq_top
    rwa [← hsup, ← sup_assoc, sup_of_le_left le_normalizer] at h
  have hnot : ¬P ≤ frattini G := fun h => hne (him.symm.trans
    (P.map_eq_bot_iff.mpr (by simpa only [π, QuotientGroup.ker_mk'] using h)))
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp hnot
  change a ∉ frattini G at ha'
  rw [frattini, Order.radical, Subgroup.mem_iInf] at ha'
  obtain ⟨H, hH⟩ := not_forall.mp ha'
  rw [Subgroup.mem_iInf] at hH
  obtain ⟨hm, hout⟩ := not_forall.mp hH
  exact ⟨p, P, H, a, hp, hn, S.isPGroup.map _, hm, ha, hout⟩

section Differences

variable {p : ℕ} {P : Subgroup G}

-- Degree strictly less than k for differences along P. In particular the
-- zero-th bound means the function vanishes identically.
private def Low (P : Subgroup G) : ℕ → (G → ZMod p) → Prop
  | 0, f => ∀ x, f x = 0
  | k + 1, f => ∀ a ∈ P, Low P k (fun x => f x - f (x * a))

private lemma Low.translate [P.Normal] {k : ℕ} {f : G → ZMod p} (hf : Low P k f) (b : G) :
    Low P k (fun x => f (x * b)) := by
  induction k generalizing f with
  | zero => exact fun x => hf (x * b)
  | succ k ih =>
    intro a ha
    have h := ih (hf (b⁻¹ * a * b) (by simpa using Subgroup.Normal.conj_mem a ha b⁻¹))
    simpa only [mul_assoc, mul_inv_cancel_left] using h

-- The right translations make the additive group of functions into a P-module.
private def shifts (p : ℕ) (P : Subgroup G) : P →* MulAut (G → Multiplicative (ZMod p)) where
  toFun a :=
    { toFun := fun f x => f (x * a)
      invFun := fun f x => f (x * (a : G)⁻¹)
      left_inv := by intro f; funext x; simp
      right_inv := by intro f; funext x; simp
      map_mul' := by intros; rfl }
  map_one' := by ext f x; change f (x * (1 : P)) = f x; simp
  map_mul' a b := by ext f x; change f (x * ((a * b : P) : G)) = f (x * a * b); simp [mul_assoc]

open SemidirectProduct in
private theorem exists_low [Finite G] [Fact p.Prime] (hP : IsPGroup p P) :
    ∃ n : ℕ, ∀ f : G → ZMod p, Low P n f := by
  let W := (G → Multiplicative (ZMod p)) ⋊[shifts p P] P
  have : Finite W := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hw : IsPGroup p W := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP
    apply IsPGroup.of_card (n := Nat.card G + m)
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun, hm, pow_add]
    exact congrArg (fun i => i ^ Nat.card G * p ^ m) (Nat.card_zmod p)
  -- In this p-group each difference is a commutator with a translation.
  have hdiff (k : ℕ) (f : G → ZMod p)
      (hf : (inl (fun x => Multiplicative.ofAdd (f x)) : W) ∈ upperCentralSeries W k) :
      Low P k f := by
    induction k generalizing f with
    | zero =>
      rw [upperCentralSeries_zero, mem_bot] at hf
      intro x
      exact congrArg (fun z : W => (z.left x).toAdd) hf
    | succ k ih =>
      intro a ha
      apply ih
      let F := fun x => Multiplicative.ofAdd (f x)
      let b : P := ⟨a, ha⟩
      have h := mem_upperCentralSeries_succ_iff.mp hf (inr b)
      have he : (inl (fun x => Multiplicative.ofAdd (f x - f (x * a))) : W) =
          inl F * inl (shifts p P b F⁻¹) := by
        rw [← map_mul]
        apply congrArg inl
        funext x
        rw [sub_eq_add_neg]
        rfl
      rw [he, inl_aut, map_inv, map_inv, ← mul_assoc, ← mul_assoc]
      exact h
  obtain ⟨n, hn⟩ := hw.isNilpotent.nilpotent'
  exact ⟨n, fun f => hdiff n f (by rw [hn]; exact mem_top _)⟩

end Differences

section Cube

open Finset

variable {n p : ℕ} {P : Subgroup G}

-- Every alternating sum vanishes when the number of available switches is
-- greater than the degree of the test function.
private def Cancels (p : ℕ) (P : Subgroup G) (v : Finset (Fin n) → G) : Prop :=
  ∀ (t : Finset (Fin n)) (k : ℕ), k ≤ t.card → ∀ f : G → ZMod p, Low P k f →
    ∑ s ∈ t.powerset, (-1 : ZMod p) ^ s.card * f (v s) = 0

private lemma cancels_one : Cancels p P (fun _ : Finset (Fin n) => 1) := by
  intro t k hk f hf
  cases k with
  | zero => simp [show f 1 = 0 from hf 1]
  | succ k =>
    have h := sum_powerset_neg_one_pow_card_of_nonempty (card_pos.mp (by omega : 0 < t.card))
    have h' := congrArg (fun z : ℤ => (z : ZMod p)) h
    rw [← sum_mul]
    have hsum : ∑ s ∈ t.powerset, (-1 : ZMod p) ^ s.card = 0 := by
      simpa using h'
    rw [hsum, zero_mul]

variable [P.Normal] {v : Finset (Fin n) → G}

private lemma Cancels.mul_const (hv : Cancels p P v) (b : G) :
    Cancels p P (fun s => v s * b) :=
  fun t k hk _ hf => hv t k hk _ (hf.translate b)

private lemma Cancels.switch (hv : Cancels p P v) (i : Fin n) {a : G} (ha : a ∈ P) :
    Cancels p P (fun s => v s * (if i ∈ s then a else 1)) := by
  intro t k hk f hf
  cases k with
  | zero => simp [show ∀ x, f x = 0 from hf]
  | succ k =>
    have he : k ≤ (t.erase i).card := by rw [card_erase_eq_ite]; split <;> omega
    have h₁ := hv t (k + 1) hk _ (hf.translate a)
    have h₂ := hv (t.erase i) k he _ (hf a ha)
    have hfilter : (t.erase i).powerset = t.powerset.filter (fun s => i ∉ s) := by
      ext s
      simp [Finset.subset_erase]
    rw [hfilter, sum_filter] at h₂
    -- Off the i-face the actual value is f(v s * a) plus one lower-order difference.
    refine Eq.trans ?_ ((congrArg₂ (· + ·) h₁ h₂).trans (zero_add _))
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases hi : i ∈ s <;> simp [hi, mul_sub]

private theorem cancels_word {a : G} (ha : a ∈ P) {I : Type} (x : I → G)
    (w : FreeGroup (I ⊕ Fin n)) :
    Cancels p P (fun s : Finset (Fin n) =>
      FreeGroup.lift (Sum.elim x (fun i => if i ∈ s then a else 1)) w) := by
  let F := fun s : Finset (Fin n) =>
    FreeGroup.lift (Sum.elim x (fun i => if i ∈ s then a else 1))
  suffices h : ∀ v, Cancels p P v → Cancels p P (fun s => v s * F s w) by
    simpa only [one_mul] using h _ cancels_one
  induction w with
  | one => intro v hv; simpa using hv
  | of i =>
    intro v hv
    cases i with
    | inl j => simpa [F] using hv.mul_const (x j)
    | inr i => simpa [F] using hv.switch i ha
  | inv_of i _ =>
    intro v hv
    cases i with
    | inl j => simpa [F] using hv.mul_const (x j)⁻¹
    | inr i => simpa [F, apply_ite Inv.inv] using hv.switch i (P.inv_mem ha)
  | mul u w hu hw =>
    intro v hv
    simpa only [map_mul, mul_assoc] using hw _ (hu _ hv)

end Cube

-- On enough extra generators, some nonempty choice of copies of a leaves the
-- relation unchanged. The number of extra generators is independent of the word.
private theorem exists_switch [Finite G] {p : ℕ} [Fact p.Prime] {P : Subgroup G}
    [P.Normal] (hP : IsPGroup p P) {a : G} (ha : a ∈ P) :
    ∃ n : ℕ, ∀ (I : Type) (x : I → G) (w : FreeGroup (I ⊕ Fin n)),
      let eval := fun s : Finset (Fin n) =>
        FreeGroup.lift (Sum.elim x (fun i => if i ∈ s then a else 1)) w
      eval ∅ = 1 → ∃ s, s.Nonempty ∧ eval s = 1 := by
  classical
  obtain ⟨n, hn⟩ := exists_low hP
  refine ⟨n, fun I x w => ?_⟩
  intro eval hzero
  by_contra h
  let f := fun g : G => if g = 1 then (1 : ZMod p) else 0
  have hsum := cancels_word ha x w Finset.univ n (by simp) f (hn f)
  change ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ZMod p) ^ s.card * f (eval s) = 0 at hsum
  rw [Finset.sum_eq_single ∅] at hsum
  · simp [hzero, f] at hsum
  · intro s _ hs
    have hne : eval s ≠ 1 := fun hrel => h ⟨s, Finset.nonempty_iff_ne_empty.mpr hs, hrel⟩
    simp [f, hne]
  · simp

private theorem exists_generating_solution (G : Type) :
    ∀ [Group G] [Finite G] [Group.IsSolvable G],
    ∃ I : Type, Finite I ∧ ∀ w : FreeGroup I, ∃ f : FreeGroup I →* G,
      f w = 1 ∧ Function.Surjective f := by
  induction G using WellFounded.induction (measure (fun G : Type => Nat.card G)).wf with
  | h G ih =>
    intro _ _ _
    cases subsingleton_or_nontrivial G with
    | inl h => exact ⟨Unit, inferInstance, fun w => ⟨1, rfl, fun g => ⟨1, h.elim _ _⟩⟩⟩
    | inr h =>
      obtain ⟨p, P, H, a, hp, hn, hP, hH, ha, hout⟩ := exists_maximal_and_pGroup G
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨n, hs⟩ := exists_switch hP ha
      have hlt : Nat.card H < Nat.card G := by
        simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt hH.lt_top
      obtain ⟨I, hI, hsol⟩ := ih H hlt
      refine ⟨I ⊕ Fin n, inferInstance, fun w => ?_⟩
      let drop := FreeGroup.lift (Sum.elim (FreeGroup.of : I → FreeGroup I) (fun _ : Fin n => 1))
      obtain ⟨f, hw, hf⟩ := hsol (drop w)
      let x := fun i => H.subtype (f (FreeGroup.of i))
      let F := fun s : Finset (Fin n) =>
        FreeGroup.lift (Sum.elim x (fun i => if i ∈ s then a else 1))
      have hzero : F ∅ = H.subtype.comp (f.comp drop) := by
        apply FreeGroup.ext_hom
        rintro (i | j) <;> simp [F, x, drop]
      obtain ⟨s, hs', hrel⟩ := hs I x w (by
        change F ∅ w = 1
        rw [hzero, MonoidHom.comp_apply, MonoidHom.comp_apply, hw, map_one])
      refine ⟨F s, hrel, MonoidHom.range_eq_top.mp (hH.2 _ ?_)⟩
      have hleft : (F s).comp (FreeGroup.map Sum.inl) = H.subtype.comp f := by
        apply FreeGroup.ext_hom
        intro i
        simp [F, x]
      refine lt_of_le_not_ge ?_ ?_
      · intro g hg
        obtain ⟨v, hv⟩ := hf ⟨g, hg⟩
        exact ⟨FreeGroup.map Sum.inl v, by
          rw [← MonoidHom.comp_apply, hleft, MonoidHom.comp_apply, hv]; rfl⟩
      · obtain ⟨i, hi⟩ := hs'
        exact fun hle => hout (hle ⟨FreeGroup.of (Sum.inr i), by simp [F, hi]⟩)

/--
**Finite soluble groups are images of one-relator groups.** Every
finite soluble group $G$ has a natural number $d$ such that for every element $w$ of the free
group on $x_1, \dots, x_d$ there is a surjective homomorphism from the one-relator group
$\langle x_1, \dots, x_d \mid w \rangle$ onto $G$. That is, Kourovka Problem 18.75 has a positive
answer.

Resolved true: the Notebook's archive records a positive answer, due to N. Nikolov and D. Segal
(2007).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 18.75 (A. Yu.
Olshanskii) (not read; unverified); resolution: N. Nikolov and D. Segal, Bull. London Math. Soc. 39
(2007), no. 2, 209-213.
-/
public theorem solubleGroupImageOfOneRelatorGroups_holds :
    solubleGroupImageOfOneRelatorGroups := by
  intro G _ _ hG
  obtain ⟨I, hI, hs⟩ := exists_generating_solution G
  refine ⟨Nat.card I, fun w => ?_⟩
  let e := FreeGroup.map (Finite.equivFin I).symm
  obtain ⟨f, hw, hf⟩ := hs (e w)
  let F := f.comp e
  have hrel : ({w} : Set (FreeGroup (Fin (Nat.card I)))) ⊆ F.ker :=
    Set.singleton_subset_iff.mpr hw
  exact ⟨QuotientGroup.lift _ F (Subgroup.normalClosure_le_normal hrel), fun g => by
    obtain ⟨v, hv⟩ := (hf.comp (FreeGroup.map_surjective (Finite.equivFin I).symm.surjective)) g
    exact ⟨PresentedGroup.mk _ v, hv⟩⟩

end MathlibExt.GroupTheory.SolubleOneRelatorQuotientKourovka18Problem75Wanted
