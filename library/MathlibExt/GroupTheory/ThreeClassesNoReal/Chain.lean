/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeClassesNoReal.HNNTree
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Nat.Pairing

/-!
# Identifying cyclic subgroups one at a time

Keep a distinguished element `a` conjugate to all its positive powers but not to its inverse.
Each remaining element is conjugate into a malnormal cyclic subgroup. Identify a generator of
one such subgroup with `a` by an HNN extension. The other subgroups either become covered too
or retain malnormality. A countable schedule treats every element of every stage.

The schedule and use of `DirectLimit` follow the construction for an index-two subgroup in
`MathlibExt.GroupTheory.TorsionFreeThreeClassesIndexTwoKourovka11Problem42`.
-/

namespace MathlibExt.GroupTheory.ThreeClassesNoReal

open HNNExtension Subgroup

variable {G H : Type} [Group G] [Group H] {A B : Subgroup G} {a x y : G}

/-- `x` belongs to one of the classes represented by `1`, `a`, and `a⁻¹`. -/
@[expose] public def Covered (a x : G) : Prop := x = 1 ∨ IsConj x a ∨ IsConj x a⁻¹

/-- Inverting both elements preserves conjugacy, by `SemiconjBy.inv_right_iff`. -/
public theorem inverse_conj (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  simpa only [IsConj, SemiconjBy.inv_right_iff] using h

private lemma Covered.map (h : Covered a x) (f : G →* H) : Covered (f a) (f x) := by
  rcases h with rfl | h | h
  · exact .inl (map_one _)
  · exact .inr (.inl (f.map_isConj h))
  · exact .inr (.inr (by simpa only [map_inv] using f.map_isConj h))

private lemma Covered.conj (h : Covered a y) (e : IsConj x y) : Covered a x := by
  rcases h with rfl | h | h
  · exact .inl (isConj_one_left.mp e)
  · exact .inr (.inl (e.trans h))
  · exact .inr (.inr (e.trans h))

private lemma cyclic_commute [IsCyclic A] (hx : x ∈ A) (hy : y ∈ A) : x * y = y * x := by
  let : CommGroup A := IsCyclic.commGroup
  exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : A) ⟨y, hy⟩)

-- Only the inclusion of the second subgroup in a conjugate of the first is needed.
private lemma overlap [IsCyclic B] (hm : Malnormal A) (hn : ¬ Separated B A) :
    ∃ s : G, ∀ b ∈ B, s * b * s⁻¹ ∈ A := by
  unfold Separated at hn
  push Not at hn
  obtain ⟨b, hb, hn, s, hs⟩ := hn
  have hne : s * b * s⁻¹ ≠ 1 := (map_ne_one_iff (MulAut.conj s) (MulAut.conj s).injective).mpr hn
  refine ⟨s, fun c hc ↦ hm hs hne _ ?_⟩
  have eq : (s * c * s⁻¹) * (s * b * s⁻¹) = (s * b * s⁻¹) * (s * c * s⁻¹) :=
    by simpa only [map_mul, MulAut.conj_apply] using
      congrArg (MulAut.conj s) (cyclic_commute hc hb)
  rwa [eq, mul_inv_cancel_right]

private lemma separated_powers [IsCyclic A] (hm : Malnormal A) (ha : IsConj (a ^ 2) a) :
    Separated A (zpowers a) := by
  intro x hx hn s hs
  obtain ⟨n, he⟩ := mem_zpowers_iff.mp hs
  obtain ⟨b, hb⟩ := isConj_iff.mp ha.symm
  have hc : IsConj (a ^ n) ((a ^ n) ^ 2) := by
    refine isConj_iff.mpr ⟨b, ?_⟩
    change MulAut.conj b (a ^ n) = _
    rw [map_zpow, MulAut.conj_apply, hb, ← zpow_natCast a 2, ← zpow_natCast (a ^ n) 2,
      ← zpow_mul, ← zpow_mul, mul_comm]
  have h : IsConj x (a ^ n) := isConj_iff.mpr ⟨s, he.symm⟩
  obtain ⟨u, hu⟩ := isConj_iff.mp ((h.trans hc).trans (h.pow 2).symm)
  have hum := hm hx hn u (hu.symm ▸ A.pow_mem hx 2)
  rw [cyclic_commute hum hx, mul_inv_cancel_right, sq] at hu
  exact hn (mul_left_cancel (show x * x = x * 1 by rw [mul_one]; exact hu.symm))

private def Available (a x : G) : Prop :=
  Covered a x ∨ ∃ C : Subgroup G, IsCyclic C ∧ Malnormal C ∧ ∃ b ∈ C, IsConj x b

private lemma Available.conj (h : Available a y) (e : IsConj x y) : Available a x := by
  rcases h with h | ⟨C, hc, hm, b, hb, h⟩
  · exact .inl (h.conj e)
  · exact .inr ⟨C, hc, hm, b, hb, e.trans h⟩

private structure Stage where
  carrier : Type
  [group : Group carrier]
  [countable : Countable carrier]
  mark : carrier
  torsion : ∀ x : carrier, IsOfFinOrder x → x = 1
  distinct : ¬ IsConj mark mark⁻¹
  powers : ∀ n : ℕ, IsConj (mark ^ (n + 1)) mark
  available : ∀ x, Available mark x

attribute [local instance] Stage.group Stage.countable

private lemma mark_ne_one (h : ¬ IsConj a a⁻¹) : a ≠ 1 := by
  rintro rfl; exact h (by simp)

private def enlarge [Countable G] (φ : A ≃* B) (hm : Malnormal A) (hs : Separated A B)
    (hf : ∀ x : G, IsOfFinOrder x → x = 1) (ha : a ∈ B) (hn : ¬ IsConj a a⁻¹)
    (hp : ∀ n : ℕ, IsConj (a ^ (n + 1)) a)
    (old : ∀ x : G, Available (of a : HNNExtension G A B φ) (of x)) : Stage where
  carrier := HNNExtension G A B φ
  countable := HNN.countable φ
  mark := of a
  torsion := HNN.torsion φ hf
  distinct := by
    intro h
    rw [← map_inv] at h
    exact hn (HNN.reflect hm hs φ ha (B.inv_mem ha) (inv_ne_one.mpr (mark_ne_one hn)) h)
  powers := fun n ↦ by rw [← map_pow]; exact of.map_isConj (hp n)
  available := by
    intro x
    rcases HNN.classify hm hs φ hf x with ⟨b, hb⟩ | ⟨C, hc, hm, hx⟩
    · exact (old b).conj hb
    · exact .inr ⟨C, hc, hm, x, hx, IsConj.refl _⟩

private lemma powers_covered (hp : ∀ n : ℕ, IsConj (a ^ (n + 1)) a) (h : x ∈ zpowers a) :
    Covered a x := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp h
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    cases n with
    | zero => exact .inl (pow_zero _)
    | succ n => exact .inr (.inl (hp n))
  | negSucc n => rw [zpow_negSucc]; exact .inr (.inr (inverse_conj (hp n)))

private lemma processed (φ : A ≃* zpowers a) (hp : ∀ n : ℕ, IsConj (a ^ (n + 1)) a)
    (h : x ∈ A) : Covered (of a : HNNExtension G A _ φ) (of x) := by
  have he := (powers_covered hp (φ ⟨x, h⟩).property).map (of : G →* HNNExtension G A _ φ)
  exact he.conj (isConj_iff.mpr ⟨t, (equiv_eq_conj (φ := φ) ⟨x, h⟩).symm⟩)

private lemma survives (φ : A ≃* zpowers a) (hm : Malnormal A)
    (hp : ∀ n : ℕ, IsConj (a ^ (n + 1)) a) (h : Available a x) :
    Available (of a : HNNExtension G A _ φ) (of x) := by
  rcases h with h | ⟨C, hc, hmc, b, hb, he⟩
  · exact .inl (h.map _)
  by_cases hd : Separated C A
  · have h' := HNN.map_malnormal φ hmc hd (separated_powers hmc (hp 1))
    let e := C.equivMapOfInjective of (of_injective φ)
    exact .inr ⟨_, isCyclic_of_surjective e e.surjective, h', of b,
      ⟨b, hb, rfl⟩, of.map_isConj he⟩
  · obtain ⟨s, hs⟩ := overlap hm hd
    have h' := processed φ hp (hs b hb)
    exact .inl (h'.conj (of.map_isConj (he.trans (isConj_iff.mpr ⟨s, rfl⟩))))

private structure Extension (S : Stage) (x : S.carrier) where
  target : Stage
  incl : S.carrier →* target.carrier
  injective : Function.Injective incl
  mark : incl S.mark = target.mark
  covered : Covered target.mark (incl x)

private noncomputable def cyclicIso (x : G) (hx : ¬ IsOfFinOrder x) :
    Multiplicative ℤ ≃* zpowers x :=
  MonoidHom.ofInjective (f := zpowersHom G x)
    (fun _ _ h ↦ (injective_zpow_iff_not_isOfFinOrder.mpr hx) h)

private lemma exists_extension (S : Stage) (x : S.carrier) : Nonempty (Extension S x) := by
  classical
  by_cases h : Covered S.mark x
  · exact ⟨⟨S, MonoidHom.id _, Function.injective_id, rfl, h⟩⟩
  obtain ⟨C, hc, hm, b, hb, he⟩ := (S.available x).resolve_left h
  obtain ⟨c, rfl⟩ := C.isCyclic_iff_exists_zpowers_eq.mp hc
  have hn : c ≠ 1 := by
    intro e
    rw [zpowers_eq_bot.mpr e, mem_bot] at hb
    apply h
    exact .inl (isConj_one_left.mp (hb ▸ he))
  let φ := (cyclicIso c (fun hf ↦ hn (S.torsion _ hf))).symm.trans
    (cyclicIso S.mark (fun hf ↦ mark_ne_one S.distinct (S.torsion _ hf)))
  let T := enlarge φ hm (separated_powers hm (S.powers 1)) S.torsion (mem_zpowers _)
    S.distinct S.powers (fun y ↦ survives φ hm S.powers (S.available y))
  exact ⟨⟨T, of, of_injective φ, rfl, (processed φ S.powers hb).conj (of.map_isConj he)⟩⟩

private noncomputable def extend (S : Stage) (x : S.carrier) : Extension S x :=
  Classical.choice (exists_extension S x)

private structure Schedule where
  stage : Stage
  entry : ℕ → stage.carrier

private noncomputable def enumerate (S : Stage) : ℕ → S.carrier :=
  (exists_surjective_nat _).choose

private noncomputable def next (n : ℕ) (s : Schedule) : Schedule :=
  let e := extend s.stage (s.entry n)
  ⟨e.target, fun k ↦ if k.unpair.1 = n + 1 then enumerate e.target k.unpair.2
    else e.incl (s.entry k)⟩

namespace Stage

variable (S : Stage)

-- At stage i reserve all slots Nat.pair i j. Later stages transport those entries.
private noncomputable def tower : ℕ → Schedule
  | 0 => ⟨S, fun k ↦ enumerate S k.unpair.2⟩
  | n + 1 => next n (tower n)

private abbrev Carrier (n : ℕ) := (S.tower n).stage.carrier

private noncomputable abbrev extensionAt (n : ℕ) :=
  extend (S.tower n).stage ((S.tower n).entry n)

private noncomputable def step (n : ℕ) : S.Carrier n →* S.Carrier (n + 1) :=
  (S.extensionAt n).incl

private noncomputable def transition (i j : ℕ) (h : i ≤ j) : S.Carrier i →* S.Carrier j :=
  Nat.leRecOn h (fun {k} f ↦ (S.step k).comp f) (MonoidHom.id _)

private lemma transition_self (i : ℕ) : S.transition i i le_rfl = MonoidHom.id _ :=
  Nat.leRecOn_self _

private lemma transition_succ (i j : ℕ) (h : i ≤ j) :
    S.transition i (j + 1) (Nat.le_succ_of_le h) = (S.step j).comp (S.transition i j h) :=
  Nat.leRecOn_succ h _

private instance directed : DirectedSystem S.Carrier (S.transition · · ·) where
  map_self i x := by rw [transition_self]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [transition_self]; rfl
    | succ k hk ih =>
      rw [transition_succ _ _ _ hk, transition_succ _ _ _ (hij.trans hk)]
      exact congrArg (S.step k) ih

private lemma injective (i j : ℕ) (h : i ≤ j) : Function.Injective (S.transition i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_self]; exact Function.injective_id
  | succ j hj ih => rw [transition_succ _ _ _ hj]; exact (S.extensionAt j).injective.comp ih

private abbrev Limit := DirectLimit S.Carrier S.transition

private noncomputable def incl (i : ℕ) : S.Carrier i →* S.Limit where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' _ _ := (DirectLimit.mul_def i _ _).symm

private lemma incl_injective (i : ℕ) : Function.Injective (S.incl i) :=
  DirectLimit.mk_injective S.transition S.injective i

private lemma incl_step (n : ℕ) (x : S.Carrier n) :
    S.incl (n + 1) (S.step n x) = S.incl n x := by
  have h := DirectLimit.mk_apply (f := S.transition) n (n + 1) x (Nat.le_succ n)
  simp only [transition_succ _ _ _ (le_refl n), transition_self, MonoidHom.comp_apply,
    MonoidHom.id_apply] at h
  exact h

private noncomputable def point : S.Limit := S.incl 0 (S.tower 0).stage.mark

private lemma incl_mark (n : ℕ) : S.incl n (S.tower n).stage.mark = S.point := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : S.step n (S.tower n).stage.mark = (S.tower (n + 1)).stage.mark :=
      (S.extensionAt n).mark
    rw [← e, incl_step, ih]

private lemma scheduled (i j n : ℕ) (h : i ≤ n) :
    S.incl n ((S.tower n).entry (Nat.pair i j)) = S.incl i (enumerate (S.tower i).stage j) := by
  induction n, h using Nat.le_induction with
  | base => cases i <;> simp [tower, next, Nat.unpair_pair]
  | succ n hn ih =>
    have h' : i ≠ n + 1 := by omega
    have he : (S.tower (n + 1)).entry (Nat.pair i j) =
        S.step n ((S.tower n).entry (Nat.pair i j)) := by
      simp only [tower, next, Nat.unpair_pair, ite_eq_right h']; rfl
    rw [he, incl_step, ih]

private lemma exhaustive (x : S.Limit) : Covered S.point x := by
  obtain ⟨i, b, rfl⟩ := DirectLimit.exists_eq_mk S.transition x
  obtain ⟨j, hj⟩ := (exists_surjective_nat (S.Carrier i)).choose_spec b
  let k := Nat.pair i j
  have he : S.incl k ((S.tower k).entry k) = S.incl i b := by
    simpa only [enumerate, hj] using S.scheduled i j k (Nat.left_le_pair i j)
  have h := (S.extensionAt k).covered.map (S.incl (k + 1))
  change Covered (S.incl (k + 1) (S.tower (k + 1)).stage.mark)
    (S.incl (k + 1) (S.step k ((S.tower k).entry k))) at h
  rw [incl_mark, incl_step, he] at h
  exact h

private lemma distinct_limit : ¬ IsConj S.point S.point⁻¹ := by
  intro h
  obtain ⟨w, hw⟩ := isConj_iff.mp h
  obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk S.transition w
  rw [← S.incl_mark i] at hw
  apply (S.tower i).stage.distinct
  refine isConj_iff.mpr ⟨x, S.incl_injective i ?_⟩
  rw [map_mul, map_mul, map_inv, map_inv]
  exact hw

private lemma torsion_limit (x : S.Limit) (h : IsOfFinOrder x) : x = 1 := by
  obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk S.transition x
  change S.incl i y = 1
  rw [(S.tower i).stage.torsion y ((S.incl_injective i).isOfFinOrder_iff.mp h), map_one]

end Stage

/-- Start with a countable torsion-free group and an HNN extension with malnormal source
separated from its target. Suppose the target contains an element `a` conjugate to all its
positive powers but not to its inverse, and the HNN extension carries every base element into
one of the classes of `1`, `a`, and `a⁻¹`. There is a torsion-free group covered by three
such classes with the two nonidentity representatives still nonconjugate. -/
public theorem complete [Countable G] (φ : A ≃* B) (hm : Malnormal A) (hs : Separated A B)
    (hf : ∀ x : G, IsOfFinOrder x → x = 1) (ha : a ∈ B) (hn : ¬ IsConj a a⁻¹)
    (hp : ∀ n : ℕ, IsConj (a ^ (n + 1)) a)
    (old : ∀ x : G, ∃ y : G, IsConj (of x : HNNExtension G A B φ) (of y) ∧ Covered a y) :
    ∃ (K : Type) (_ : Group K) (b : K), (∀ x : K, IsOfFinOrder x → x = 1) ∧
      ¬ IsConj b b⁻¹ ∧ ∀ x, Covered b x := by
  have h (x : G) : Available (of a : HNNExtension G A B φ) (of x) := by
    obtain ⟨y, hy, hc⟩ := old x
    exact .inl ((hc.map of).conj hy)
  let S := enlarge φ hm hs hf ha hn hp h
  exact ⟨S.Limit, inferInstance, S.point, S.torsion_limit, S.distinct_limit, S.exhaustive⟩

end MathlibExt.GroupTheory.ThreeClassesNoReal
