/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The structure of permutation centralizers

Given a permutation `g` of a finite type `α` with cycle-length partition `μ = g.partition.parts`
(including one `1`-cycle for each fixed point), the centralizer of `g` in `Perm α` is isomorphic
to the direct product over distinct cycle lengths `j` of the wreath products
`(Fin (μ.count j) → Multiplicative (ZMod j)) ⋊[mulAutArrow] Perm (Fin (μ.count j))`.

## Main results

* `Equiv.Perm.centralizer_mulEquiv_cycleWreathProducts`: isomorphism between
  `Subgroup.centralizer {g}` and the product of cycle wreath products indexed by `μ.toFinset`.

## Implementation notes

We construct a canonical model permutation `modelPerm μ` on the disjoint union
`ModelType μ := (j : μ.toFinset) × Fin (μ.count j.val) × ZMod j.val` acting as addition by `1`
in the third coordinate. Using `Function.minimalPeriod`, each orbit of `g` is identified with
`ZMod m` for its cardinality `m`, and matching orbit counts with `g.partition.parts` yields a
conjugating bijection `α ≃ ModelType μ`. On the model, a commuting permutation preserves the
cycle-length coordinate (determined by its minimal period), permutes the cycles of each length,
and rotates each cycle, giving a multiplicative isomorphism with the wreath-product group.

## References

* R. M. Adin, P. Hegedüs and Y. Roichman, *Higher Lie characters and cyclic descent extension on
  conjugacy classes*, Algebraic Combinatorics 6 (2023), no. 6, 1557–1591
  (§1.2.1, Definition 1.6, p. 1559).
-/

namespace Equiv.Perm

section Helpers

private abbrev ModelType (μ : Multiset ℕ) : Type :=
  (j : μ.toFinset) × Fin (μ.count j.val) × ZMod j.val

private def modelPerm (μ : Multiset ℕ) : Perm (ModelType μ) where
  toFun p := ⟨p.1, p.2.1, p.2.2 + 1⟩
  invFun p := ⟨p.1, p.2.1, p.2.2 - 1⟩
  left_inv p := by rcases p with ⟨j, i, t⟩; simp
  right_inv p := by rcases p with ⟨j, i, t⟩; simp

private theorem modelPerm_iterate (μ : Multiset ℕ) (k : ℕ) (p : ModelType μ) :
    (modelPerm μ)^[k] p = ⟨p.1, p.2.1, p.2.2 + (k : ZMod p.1.val)⟩ := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    rcases p with ⟨j, i, t⟩
    change (⟨j, i, (t + 1) + (k : ZMod j.val)⟩ : ModelType μ) =
      ⟨j, i, t + ((k + 1 : ℕ) : ZMod j.val)⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    push_cast
    ring

private theorem modelPerm_iterate_eq_self_iff (μ : Multiset ℕ) (k : ℕ) (p : ModelType μ) :
    (modelPerm μ)^[k] p = p ↔ p.1.val ∣ k := by
  rw [modelPerm_iterate]
  rcases p with ⟨j, i, t⟩
  constructor
  · intro h
    have hsnd : (i, t + (k : ZMod j.val)) = (i, t) :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have ht : t + (k : ZMod j.val) = t := congrArg Prod.snd hsnd
    have hk : (k : ZMod j.val) = 0 := by simpa using congrArg (fun x => x - t) ht
    exact (ZMod.natCast_eq_zero_iff k j.val).mp hk
  · intro hd
    have hk : (k : ZMod j.val) = 0 := (ZMod.natCast_eq_zero_iff k j.val).mpr hd
    simp [hk]

private abbrev WreathProd (μ : Multiset ℕ) : Type :=
  (j : μ.toFinset) →
    (Fin (μ.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
      Perm (Fin (μ.count j.val))

private def wreathToPerm (μ : Multiset ℕ) (w : WreathProd μ) : Perm (ModelType μ) where
  toFun p := ⟨p.1, (w p.1).right p.2.1, ((w p.1).left ((w p.1).right p.2.1)).toAdd + p.2.2⟩
  invFun p := ⟨p.1, (w p.1).right⁻¹ p.2.1, p.2.2 - ((w p.1).left p.2.1).toAdd⟩
  left_inv p := by rcases p with ⟨j, i, t⟩; simp
  right_inv p := by rcases p with ⟨j, i, t⟩; simp

private theorem wreathToPerm_comm (μ : Multiset ℕ) (w : WreathProd μ) :
    wreathToPerm μ w ∈ Subgroup.centralizer ({modelPerm μ} : Set (Perm (ModelType μ))) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  apply Equiv.ext
  rintro ⟨j, i, t⟩
  change (wreathToPerm μ w) ((modelPerm μ) ⟨j, i, t⟩) =
    (modelPerm μ) ((wreathToPerm μ w) ⟨j, i, t⟩)
  dsimp [wreathToPerm, modelPerm]
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
  ring

private def wreathToCentralizer (μ : Multiset ℕ) :
    WreathProd μ →* Subgroup.centralizer ({modelPerm μ} : Set (Perm (ModelType μ))) where
  toFun w := ⟨wreathToPerm μ w, wreathToPerm_comm μ w⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨j, i, t⟩
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (zero_add t)))
  map_mul' w₁ w₂ := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨j, i, t⟩
    dsimp [wreathToPerm, SemidirectProduct.mul_left, SemidirectProduct.mul_right, Perm.mul_apply]
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    change (((w₁ j).left ((w₁ j).right ((w₂ j).right i))) *
        (mulAutArrow (w₁ j).right (w₂ j).left)
          ((w₁ j).right ((w₂ j).right i))).toAdd + t = _
    have hact : (mulAutArrow (w₁ j).right (w₂ j).left) ((w₁ j).right ((w₂ j).right i)) =
        (w₂ j).left ((w₂ j).right i) := by
      change (w₂ j).left ((w₁ j).right⁻¹ ((w₁ j).right ((w₂ j).right i))) = _
      simp
    rw [hact, toAdd_mul, add_assoc]

private theorem wreathToCentralizer_bijective (μ : Multiset ℕ) (hpos : ∀ j ∈ μ, 0 < j) :
    Function.Bijective (wreathToCentralizer μ) := by
  have instNeZero : ∀ j : μ.toFinset, NeZero j.val :=
    fun j => ⟨(hpos j.val (Multiset.mem_toFinset.mp j.2)).ne'⟩
  constructor
  · intro w₁ w₂ h
    have hp : ∀ p : ModelType μ, wreathToPerm μ w₁ p = wreathToPerm μ w₂ p :=
      fun p => congrArg (fun x => x.1 p) h
    funext j
    have hright : (w₁ j).right = (w₂ j).right := by
      ext i
      have hi := eq_of_heq (Sigma.mk.inj_iff.mp (hp ⟨j, i, 0⟩)).2
      exact congrArg (fun x => x.val) (congrArg Prod.fst hi)
    have hleft : (w₁ j).left = (w₂ j).left := by
      funext i'
      have hi := eq_of_heq (Sigma.mk.inj_iff.mp (hp ⟨j, (w₁ j).right⁻¹ i', 0⟩)).2
      have h2 : ((w₁ j).left ((w₁ j).right ((w₁ j).right⁻¹ i'))).toAdd + 0 =
          ((w₂ j).left ((w₂ j).right ((w₁ j).right⁻¹ i'))).toAdd + 0 :=
        congrArg Prod.snd hi
      rw [← hright] at h2
      have h2' : ((w₁ j).left i').toAdd = ((w₂ j).left i').toAdd := by simpa using h2
      exact Multiplicative.toAdd.injective h2'
    exact SemidirectProduct.ext hleft hright
  · rintro ⟨τ, hτ⟩
    have hcomm : ∀ p : ModelType μ, τ (modelPerm μ p) = modelPerm μ (τ p) := by
      intro p
      have hm : modelPerm μ * τ = τ * modelPerm μ :=
        (Subgroup.mem_centralizer_singleton_iff.mp hτ).symm.eq
      exact congrArg (fun σ : Perm (ModelType μ) => σ p) hm.symm
    have hiter : ∀ (k : ℕ) (p : ModelType μ),
        τ ((modelPerm μ)^[k] p) = (modelPerm μ)^[k] (τ p) := by
      intro k
      induction k with
      | zero => intro p; rfl
      | succ k ih =>
        intro p
        rw [Function.iterate_succ_apply, ih, hcomm, Function.iterate_succ_apply]
    have hfst : ∀ p : ModelType μ, (τ p).1 = p.1 := by
      intro p
      apply Subtype.ext
      apply Nat.dvd_antisymm
      · have h1 : (modelPerm μ)^[p.1.val] p = p :=
          (modelPerm_iterate_eq_self_iff μ p.1.val p).mpr (dvd_refl _)
        have h2 : (modelPerm μ)^[p.1.val] (τ p) = τ p := by rw [← hiter, h1]
        exact (modelPerm_iterate_eq_self_iff μ p.1.val (τ p)).mp h2
      · have h1 : (modelPerm μ)^[(τ p).1.val] (τ p) = τ p :=
          (modelPerm_iterate_eq_self_iff μ (τ p).1.val (τ p)).mpr (dvd_refl _)
        have h2 : (modelPerm μ)^[(τ p).1.val] p = p := by
          apply τ.injective; rw [hiter, h1]
        exact (modelPerm_iterate_eq_self_iff μ (τ p).1.val p).mp h2
    let tauPair : ∀ (j : μ.toFinset), Fin (μ.count j.val) →
        Fin (μ.count j.val) × ZMod j.val := fun j i =>
      cast (congrArg (fun x : μ.toFinset => Fin (μ.count x.val) × ZMod x.val)
        (hfst ⟨j, i, 0⟩)) (τ ⟨j, i, 0⟩).2
    have htau_eq : ∀ (j : μ.toFinset) (i : Fin (μ.count j.val)),
        τ ⟨j, i, 0⟩ = ⟨j, tauPair j i⟩ := fun j i =>
      Sigma.ext (hfst ⟨j, i, 0⟩) (cast_heq _ _).symm
    have hrot : ∀ (j : μ.toFinset) (i : Fin (μ.count j.val)) (t : ZMod j.val),
        τ ⟨j, i, t⟩ = ⟨j, (tauPair j i).1, (tauPair j i).2 + t⟩ := by
      intro j i t
      have ht : (modelPerm μ)^[t.val] ⟨j, i, 0⟩ = ⟨j, i, t⟩ := by
        rw [modelPerm_iterate]
        simp
      rw [← ht, hiter, htau_eq j i, modelPerm_iterate]
      simp
    have hfin_inj : ∀ j : μ.toFinset,
        Function.Injective (fun i : Fin (μ.count j.val) => (tauPair j i).1) := by
      intro j i₁ i₂ hi
      dsimp only at hi
      have h1 := hrot j i₁ ((tauPair j i₂).2 - (tauPair j i₁).2)
      rw [hi, add_sub_cancel] at h1
      have h2 : τ ⟨j, i₂, 0⟩ =
          ⟨j, (tauPair j i₂).1, (tauPair j i₂).2⟩ := htau_eq j i₂
      have heq_in :
          (⟨j, i₁, (tauPair j i₂).2 - (tauPair j i₁).2⟩ : ModelType μ) =
            ⟨j, i₂, 0⟩ :=
        τ.injective (h1.trans h2.symm)
      exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp heq_in).2)
    let σ : ∀ j : μ.toFinset, Perm (Fin (μ.count j.val)) := fun j =>
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hfin_inj j))
    let r : ∀ j : μ.toFinset, Fin (μ.count j.val) → Multiplicative (ZMod j.val) := fun j i' =>
      Multiplicative.ofAdd (tauPair j ((σ j)⁻¹ i')).2
    refine ⟨fun j => ⟨r j, σ j⟩, ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨j, i, t⟩
    have happly : (wreathToCentralizer μ (fun j => ⟨r j, σ j⟩)).1 ⟨j, i, t⟩ =
        ⟨j, (σ j) i, ((r j) ((σ j) i)).toAdd + t⟩ := rfl
    rw [happly, hrot j i t]
    simp [r, σ]

private def sameCycleSetoid {α : Type*} (g : Perm α) : Setoid α where
  r := g.SameCycle
  iseqv := ⟨SameCycle.refl g, SameCycle.symm, SameCycle.trans⟩

private theorem iterate_eq_self_iff_minimalPeriod_dvd {α : Type*}
    (g : Perm α) (x : α) (k : ℕ) :
    (g ^ k) x = x ↔ Function.minimalPeriod g x ∣ k := by
  change g^[k] x = x ↔ Function.minimalPeriod g x ∣ k
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

private theorem mem_periodicPts_of_finite {α : Type*} [Finite α] (g : Perm α) (x : α) :
    x ∈ Function.periodicPts g := by
  have : Fintype α := Fintype.ofFinite α
  refine ⟨orderOf g, orderOf_pos g, ?_⟩
  change (g ^ orderOf g) x = x
  rw [pow_orderOf_eq_one, Perm.one_apply]

private theorem minimalPeriod_pos {α : Type*} [Finite α] (g : Perm α) (x : α) :
    0 < Function.minimalPeriod g x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_finite g x)

private theorem minimalPeriod_eq_of_sameCycle {α : Type*}
    (g : Perm α) {x y : α} (h : g.SameCycle x y) :
    Function.minimalPeriod g x = Function.minimalPeriod g y := by
  obtain ⟨n, rfl⟩ := h
  apply Nat.dvd_antisymm
  · rw [← iterate_eq_self_iff_minimalPeriod_dvd]
    have hy : (g ^ Function.minimalPeriod g ((g ^ n) x)) ((g ^ n) x) = (g ^ n) x :=
      (iterate_eq_self_iff_minimalPeriod_dvd g _ _).mpr (dvd_refl _)
    have : (g ^ n) ((g ^ Function.minimalPeriod g ((g ^ n) x)) x) = (g ^ n) x := by
      rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add, Perm.mul_apply]
      exact hy
    exact (g ^ n).injective this
  · rw [← iterate_eq_self_iff_minimalPeriod_dvd]
    have hx : (g ^ Function.minimalPeriod g x) x = x :=
      (iterate_eq_self_iff_minimalPeriod_dvd g _ _).mpr (dvd_refl _)
    rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add, Perm.mul_apply,
      zpow_natCast, hx]

private theorem orbit_equiv_zmod {α : Type*} [Finite α]
    (g : Perm α) (x : α) :
    let m := Function.minimalPeriod g x
    let _ : NeZero m := ⟨(minimalPeriod_pos g x).ne'⟩
    ∃ e : ZMod m ≃ { y : α // g.SameCycle x y },
      ∀ t : ZMod m, (e (t + 1)).1 = g (e t).1 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  dsimp only
  let m := Function.minimalPeriod g x
  have hm : 0 < m := minimalPeriod_pos g x
  let _ : NeZero m := ⟨hm.ne'⟩
  let f : ZMod m → { y : α // g.SameCycle x y } :=
    fun t => ⟨(g ^ t.val) x, ⟨(t.val : ℤ), by rw [zpow_natCast]⟩⟩
  have hpow_mod : ∀ k : ℕ, (g ^ (k % m)) x = (g ^ k) x := by
    intro k
    have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    conv_rhs => rw [hdiv, pow_add, Perm.mul_apply]
    have hper : (g ^ (m * (k / m))) x = x :=
      (iterate_eq_self_iff_minimalPeriod_dvd g x _).mpr (dvd_mul_right m _)
    have hcomm : (g ^ (m * (k / m))) ((g ^ (k % m)) x) =
        (g ^ (k % m)) ((g ^ (m * (k / m))) x) := by
      rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply]
    rw [hcomm, hper]
  have hinj : Function.Injective f := by
    intro s t hst
    have hval : (g ^ s.val) x = (g ^ t.val) x := congrArg Subtype.val hst
    apply ZMod.val_injective m
    rcases le_total s.val t.val with hle | hle
    · have hd : (g ^ (t.val - s.val)) x = x := by
        apply (g ^ s.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, hval]
      have hdvd : m ∣ t.val - s.val := (iterate_eq_self_iff_minimalPeriod_dvd g x _).mp hd
      have hlt : t.val - s.val < m := lt_of_le_of_lt (Nat.sub_le _ _) t.val_lt
      have hzero : t.val - s.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · have hd : (g ^ (s.val - t.val)) x = x := by
        apply (g ^ t.val).injective
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, hval]
      have hdvd : m ∣ s.val - t.val := (iterate_eq_self_iff_minimalPeriod_dvd g x _).mp hd
      have hlt : s.val - t.val < m := lt_of_le_of_lt (Nat.sub_le _ _) s.val_lt
      have hzero : s.val - t.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hxy⟩
    obtain ⟨k, _, _, rfl⟩ := SameCycle.exists_pow_eq g hxy
    refine ⟨(k : ZMod m), Subtype.ext ?_⟩
    change (g ^ (k : ZMod m).val) x = (g ^ k) x
    rw [ZMod.val_natCast, hpow_mod]
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun t => ?_⟩
  change (g ^ (t + 1).val) x = g ((g ^ t.val) x)
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, hpow_mod, pow_succ', Perm.mul_apply]

private theorem minimalPeriod_eq_card_orbit {α : Type*} [Fintype α] [DecidableEq α]
    (g : Perm α) (x : α) :
    Function.minimalPeriod g x = Fintype.card { y : α // g.SameCycle x y } := by
  classical
  let m := Function.minimalPeriod g x
  let _ : NeZero m := ⟨(minimalPeriod_pos g x).ne'⟩
  obtain ⟨e, _⟩ := orbit_equiv_zmod g x
  rw [← Fintype.card_congr e, ZMod.card]

private theorem minimalPeriod_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α]
    (g : Perm α) (x : α) :
    Function.minimalPeriod g x = 1 ↔ x ∉ g.support := by
  rw [mem_support, not_not, Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt]

private theorem orbit_card_count_eq_partition_count {α : Type*} [Fintype α] [DecidableEq α]
    (g : Perm α) (j : ℕ) :
    let _ := sameCycleSetoid g
    let orbitLen : Quotient (sameCycleSetoid g) → ℕ :=
      Quotient.lift (Function.minimalPeriod g) (fun _ _ h => minimalPeriod_eq_of_sameCycle g h)
    Nat.card { o : Quotient (sameCycleSetoid g) // orbitLen o = j } =
      g.partition.parts.count j := by
  classical
  let orbitLen : Quotient (sameCycleSetoid g) → ℕ :=
    Quotient.lift (Function.minimalPeriod g) (fun _ _ h => minimalPeriod_eq_of_sameCycle g h)
  change Nat.card { o : Quotient (sameCycleSetoid g) // orbitLen o = j } =
    g.partition.parts.count j
  rw [parts_partition, Multiset.count_add]
  by_cases hj0 : j = 0
  · subst hj0
    have h0 : 0 ∉ g.cycleType := fun h => by
      have := two_le_of_mem_cycleType h; omega
    rw [Multiset.count_eq_zero.mpr h0, Multiset.count_replicate, ite_eq_right (by decide), add_zero]
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨o, ho⟩ => ?_⟩
    induction o using Quotient.inductionOn with
    | _ x => exact (minimalPeriod_pos g x).ne' ho
  · by_cases hj1 : j = 1
    · subst hj1
      have h1 : 1 ∉ g.cycleType := fun h => by
        have := two_le_of_mem_cycleType h; omega
      rw [Multiset.count_eq_zero.mpr h1, Multiset.count_replicate_self, zero_add]
      have hfix_card : Fintype.card { x : α // x ∉ g.support } =
          Fintype.card α - g.support.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      rw [← hfix_card, Nat.card_eq_fintype_card]
      refine Fintype.card_congr ?_
      refine (Equiv.ofBijective
        (fun x : { x : α // x ∉ g.support } =>
          ⟨Quotient.mk (sameCycleSetoid g) x.1,
            (minimalPeriod_eq_one_iff g x.1).mpr x.2⟩) ?_).symm
      constructor
      · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
        have hsc : g.SameCycle x y := Quotient.exact (congrArg Subtype.val hxy)
        obtain ⟨n, rfl⟩ := hsc
        have hfix : Function.IsFixedPt g x := by
          change g x = x
          simpa [mem_support] using hx
        have hpow : (g ^ n) x = x := hfix.perm_zpow n
        exact Subtype.ext hpow.symm
      · rintro ⟨o, ho⟩
        induction o using Quotient.inductionOn with
        | _ x => exact ⟨⟨x, (minimalPeriod_eq_one_iff g x).mp ho⟩, rfl⟩
    · have hj2 : 2 ≤ j := by omega
      rw [Multiset.count_replicate, ite_eq_right (Ne.symm hj1), add_zero]
      rw [cycleType_def, Multiset.count_map]
      have hcard_eq :
          (Multiset.filter (fun a : Perm α => j = (Finset.card ∘ support) a)
            g.cycleFactorsFinset.val).card =
          Fintype.card { c : Perm α // c ∈ g.cycleFactorsFinset ∧ c.support.card = j } := by
        change (g.cycleFactorsFinset.filter (fun c => j = c.support.card)).card = _
        rw [Fintype.card_subtype]
        congr 1
        ext c
        simp [eq_comm]
      rw [hcard_eq, Nat.card_eq_fintype_card]
      refine Fintype.card_congr ?_
      have hcyc_ne : ∀ c ∈ g.cycleFactorsFinset, c.support.Nonempty := fun c hc =>
        (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      let toCyc : { o : Quotient (sameCycleSetoid g) // orbitLen o = j } →
          { c : Perm α // c ∈ g.cycleFactorsFinset ∧ c.support.card = j } := fun ⟨o, ho⟩ =>
        ⟨Quotient.lift g.cycleOf (fun _ _ (h : g.SameCycle _ _) => h.cycleOf_eq) o, by
          induction o using Quotient.inductionOn with
          | _ x =>
            have hxs : x ∈ g.support := by
              by_contra hxn
              have := (minimalPeriod_eq_one_iff g x).mpr hxn
              have ho' : Function.minimalPeriod g x = j := ho
              omega
            refine ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr hxs, ?_⟩
            have hsup : (g.cycleOf x).support = Finset.univ.filter (g.SameCycle x) := by
              ext y
              rw [Finset.mem_filter, and_iff_right (Finset.mem_univ y), mem_support_cycleOf_iff]
              exact ⟨fun h => h.1, fun hsc => ⟨hsc, hxs⟩⟩
            change (g.cycleOf x).support.card = j
            rw [hsup, ← Fintype.card_subtype, ← minimalPeriod_eq_card_orbit g x]
            exact ho⟩
      refine Equiv.ofBijective toCyc ⟨?_, ?_⟩
      · rintro ⟨o₁, h₁⟩ ⟨o₂, h₂⟩ heq
        induction o₁ using Quotient.inductionOn with
        | _ x =>
          induction o₂ using Quotient.inductionOn with
          | _ y =>
            have hc : g.cycleOf x = g.cycleOf y := congrArg Subtype.val heq
            have hxs : x ∈ g.support := by
              by_contra hxn
              have := (minimalPeriod_eq_one_iff g x).mpr hxn
              have h1' : Function.minimalPeriod g x = j := h₁
              omega
            have hmem : x ∈ (g.cycleOf y).support := by
              rw [← hc, mem_support_cycleOf_iff]
              exact ⟨SameCycle.refl g x, hxs⟩
            have hsc : g.SameCycle y x := (mem_support_cycleOf_iff.mp hmem).1
            exact Subtype.ext (Quotient.sound hsc.symm)
      · rintro ⟨c, hc_mem, hc_card⟩
        obtain ⟨x, hx⟩ := hcyc_ne c hc_mem
        have hxs : x ∈ g.support := mem_cycleFactorsFinset_support_le hc_mem hx
        have hceq : g.cycleOf x = c :=
          ((eq_cycleOf_of_mem_cycleFactorsFinset_iff g c hc_mem x).mpr hx).symm
        have hlen : Function.minimalPeriod g x = j := by
          rw [minimalPeriod_eq_card_orbit g x, Fintype.card_subtype]
          have hsup : (g.cycleOf x).support = Finset.univ.filter (g.SameCycle x) := by
            ext y
            rw [Finset.mem_filter, and_iff_right (Finset.mem_univ y), mem_support_cycleOf_iff]
            exact ⟨fun h => h.1, fun hsc => ⟨hsc, hxs⟩⟩
          rw [← hsup, hceq, hc_card]
        exact ⟨⟨Quotient.mk (sameCycleSetoid g) x, hlen⟩, Subtype.ext hceq⟩

private def zmodEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃ ZMod b :=
  h ▸ Equiv.refl (ZMod a)

private theorem zmodEquivOfEq_add_one {a b : ℕ} (h : a = b) (t : ZMod a) :
    zmodEquivOfEq h (t + 1) = zmodEquivOfEq h t + 1 := by
  subst h
  rfl

private theorem exists_conj_modelPerm {α : Type*} [Fintype α] [DecidableEq α] (g : Perm α) :
    ∃ e : α ≃ ModelType g.partition.parts,
      ∀ x : α, e (g x) = modelPerm g.partition.parts (e x) := by
  classical
  let μ := g.partition.parts
  let orbitLen : Quotient (sameCycleSetoid g) → ℕ :=
    Quotient.lift (Function.minimalPeriod g) (fun _ _ h => minimalPeriod_eq_of_sameCycle g h)
  have horb_mem : ∀ o : Quotient (sameCycleSetoid g), orbitLen o ∈ μ.toFinset := by
    intro o
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, ← orbit_card_count_eq_partition_count g]
    exact Nat.card_pos_iff.mpr ⟨⟨o, rfl⟩, inferInstance⟩
  have hcount : ∀ j : μ.toFinset,
      Nonempty (Fin (μ.count j.val) ≃
        { o : Quotient (sameCycleSetoid g) // orbitLen o = j.val }) := by
    intro j
    apply Fintype.card_eq.mp
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orbit_card_count_eq_partition_count g j.val]
  let φ : ∀ j : μ.toFinset,
      Fin (μ.count j.val) ≃ { o : Quotient (sameCycleSetoid g) // orbitLen o = j.val } :=
    fun j => (hcount j).some
  have hrep_len : ∀ (j : μ.toFinset) (i : Fin (μ.count j.val)),
      Function.minimalPeriod g (Quotient.out (φ j i).1) = j.val := by
    intro j i
    have h1 : orbitLen (φ j i).1 = j.val := (φ j i).2
    have h2 : orbitLen (Quotient.mk (sameCycleSetoid g) (Quotient.out (φ j i).1)) =
        orbitLen (φ j i).1 := by rw [Quotient.out_eq]
    exact h2.trans h1
  have hcycle_equiv : ∀ (j : μ.toFinset) (i : Fin (μ.count j.val)),
      ∃ e : ZMod j.val ≃ { y : α // g.SameCycle (Quotient.out (φ j i).1) y },
        ∀ t : ZMod j.val, (e (t + 1)).1 = g (e t).1 := by
    intro j i
    obtain ⟨e, he⟩ := orbit_equiv_zmod g (Quotient.out (φ j i).1)
    have hm : Function.minimalPeriod g (Quotient.out (φ j i).1) = j.val := hrep_len j i
    refine ⟨(zmodEquivOfEq hm.symm).trans e, fun t => ?_⟩
    change (e (zmodEquivOfEq hm.symm (t + 1))).1 = g (e (zmodEquivOfEq hm.symm t)).1
    rw [zmodEquivOfEq_add_one, he]
  let ψ : ∀ (j : μ.toFinset) (i : Fin (μ.count j.val)),
      ZMod j.val ≃ { y : α // g.SameCycle (Quotient.out (φ j i).1) y } :=
    fun j i => (hcycle_equiv j i).choose
  have hψ : ∀ (j : μ.toFinset) (i : Fin (μ.count j.val)) (t : ZMod j.val),
      (ψ j i (t + 1)).1 = g (ψ j i t).1 :=
    fun j i t => (hcycle_equiv j i).choose_spec t
  let invMap : ModelType μ → α := fun ⟨j, i, t⟩ => (ψ j i t).1
  have hinj : Function.Injective invMap := by
    rintro ⟨j₁, i₁, t₁⟩ ⟨j₂, i₂, t₂⟩ h
    have h' : (ψ j₁ i₁ t₁).1 = (ψ j₂ i₂ t₂).1 := h
    have hsc : g.SameCycle (Quotient.out (φ j₁ i₁).1) (Quotient.out (φ j₂ i₂).1) :=
      (ψ j₁ i₁ t₁).2.trans (by rw [h']; exact (ψ j₂ i₂ t₂).2.symm)
    have ho : (φ j₁ i₁).1 = (φ j₂ i₂).1 := by
      have := Quotient.sound (s := sameCycleSetoid g) hsc
      simpa [Quotient.out_eq] using this
    have hj : j₁ = j₂ :=
      Subtype.ext ((φ j₁ i₁).2.symm.trans ((congrArg orbitLen ho).trans (φ j₂ i₂).2))
    subst hj
    have hi : i₁ = i₂ := (φ j₁).injective (Subtype.ext ho)
    subst hi
    have ht : t₁ = t₂ := (ψ j₁ i₁).injective (Subtype.ext h')
    subst ht
    rfl
  have hsurj : Function.Surjective invMap := by
    intro y
    let o : Quotient (sameCycleSetoid g) := Quotient.mk (sameCycleSetoid g) y
    let j : μ.toFinset := ⟨orbitLen o, horb_mem o⟩
    let i : Fin (μ.count j.val) := (φ j).symm ⟨o, rfl⟩
    have ho : (φ j i).1 = o := congrArg Subtype.val ((φ j).apply_symm_apply ⟨o, rfl⟩)
    have hsc : g.SameCycle (Quotient.out (φ j i).1) y := by
      have hmk : Quotient.mk (sameCycleSetoid g) (Quotient.out (φ j i).1) =
          Quotient.mk (sameCycleSetoid g) y := by rw [Quotient.out_eq, ho]
      exact Quotient.exact hmk
    obtain ⟨t, ht⟩ := (ψ j i).surjective ⟨y, hsc⟩
    exact ⟨⟨j, i, t⟩, congrArg Subtype.val ht⟩
  let eInv : ModelType μ ≃ α := Equiv.ofBijective invMap ⟨hinj, hsurj⟩
  refine ⟨eInv.symm, fun x => ?_⟩
  apply eInv.injective
  rw [Equiv.apply_symm_apply]
  rcases h : eInv.symm x with ⟨j, i, t⟩
  have hx : invMap ⟨j, i, t⟩ = x := by
    change eInv ⟨j, i, t⟩ = x
    rw [← h, Equiv.apply_symm_apply]
  rw [← hx]
  exact (hψ j i t).symm

end Helpers

/-- **Structure of a permutation centralizer by cycle length.** Let $g$ be a permutation of a
finite set $X$ with $n$ elements. If $a_j$ counts its cycles of length $j$, including one
$1$-cycle for each fixed point, then the centralizer of $g$ is isomorphic to
$\prod_{j:\,a_j>0}((\mathbb Z/j\mathbb Z)^{a_j}\rtimes S_{a_j})$.
In the $j$th factor, $\sigma$ acts on a tuple $r$ of rotations by
$(\sigma\cdot r)_i = r_{\sigma^{-1}(i)}$. The outer product has componentwise multiplication;
when $X$ is empty it is the trivial group.

Source: [R. M. Adin, P. Hegedüs and Y. Roichman, *Higher Lie characters and cyclic descent
extension on conjugacy classes* (§1.2.1, Definition 1.6, p. 1559)][adin2023higherlie]. -/
public theorem centralizer_mulEquiv_cycleWreathProducts {α : Type*} [Fintype α]
    [DecidableEq α] (g : Perm α) :
    let μ := g.partition.parts
    Nonempty (Subgroup.centralizer ({g} : Set (Perm α)) ≃*
      ((j : μ.toFinset) →
        (Fin (μ.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
          Perm (Fin (μ.count j.val)))) := by
  dsimp only
  obtain ⟨e, he⟩ := exists_conj_modelPerm g
  have hconj : e.permCongr g = modelPerm g.partition.parts := by
    apply Equiv.ext
    intro p
    simp [Equiv.permCongr_apply, he]
  have hmul : ∀ σ τ : Perm α, e.permCongr (σ * τ) = e.permCongr σ * e.permCongr τ := by
    intro σ τ
    apply Equiv.ext
    intro p
    simp [Equiv.permCongr_apply, Perm.mul_apply]
  have hmul_symm : ∀ σ τ : Perm (ModelType g.partition.parts),
      e.permCongr.symm (σ * τ) = e.permCongr.symm σ * e.permCongr.symm τ := by
    intro σ τ
    apply Equiv.ext
    intro x
    simp [Equiv.permCongr_symm, Equiv.permCongr_apply, Perm.mul_apply]
  let cEquiv : Subgroup.centralizer ({g} : Set (Perm α)) ≃*
      Subgroup.centralizer ({modelPerm g.partition.parts} :
        Set (Perm (ModelType g.partition.parts))) :=
    { toFun := fun ⟨τ, hτ⟩ => ⟨e.permCongr τ, by
        rw [Subgroup.mem_centralizer_singleton_iff] at hτ ⊢
        change e.permCongr τ * modelPerm g.partition.parts =
          modelPerm g.partition.parts * e.permCongr τ
        rw [← hconj, ← hmul, ← hmul, hτ.eq]⟩
      invFun := fun ⟨τ, hτ⟩ => ⟨e.permCongr.symm τ, by
        rw [Subgroup.mem_centralizer_singleton_iff] at hτ ⊢
        change e.permCongr.symm τ * g = g * e.permCongr.symm τ
        have h := congrArg e.permCongr.symm hτ.eq
        rw [hmul_symm, hmul_symm, ← hconj, Equiv.symm_apply_apply] at h
        exact h⟩
      left_inv := fun ⟨τ, _⟩ => Subtype.ext (e.permCongr.symm_apply_apply τ)
      right_inv := fun ⟨τ, _⟩ => Subtype.ext (e.permCongr.apply_symm_apply τ)
      map_mul' := fun ⟨τ₁, _⟩ ⟨τ₂, _⟩ => Subtype.ext (hmul τ₁ τ₂) }
  let wEquiv : WreathProd g.partition.parts ≃*
      Subgroup.centralizer ({modelPerm g.partition.parts} :
        Set (Perm (ModelType g.partition.parts))) :=
    MulEquiv.ofBijective (wreathToCentralizer g.partition.parts)
      (wreathToCentralizer_bijective g.partition.parts fun j hj => g.partition.parts_pos hj)
  exact ⟨cEquiv.trans wEquiv.symm⟩

end Equiv.Perm
