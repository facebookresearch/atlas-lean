/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.Hom.End
import MathlibExt.GroupTheory.NilpotentIteratedCommutator

/-!
# Soluble groups with a splitting automorphism of prime order

A soluble group, finite or infinite, is nilpotent if it has an automorphism `φ` of prime order `p`
that fixes only the identity and makes each product `g * φ g * ⋯ * φ^(p-1) g` trivial. This is
Problem 1.10 of the Kourovka Notebook. The proposition without the condition on fixed points is
defined here too.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.10 (Yu. M.
Gorchakov) (not read; unverified). UnsolvedMath record UM-00700008 (`KOU-1.10`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10Wanted

open scoped commutatorElement

/-- The automorphism `φ` is splitting with respect to `p`: `g · φ(g) · φ²(g) ⋯ φ^(p-1)(g) = 1` for
every `g` (Kourovka 1.10 takes `p` to be the order of `φ`). -/
def IsSplitting {G : Type} [Group G] (φ : MulAut G) (p : ℕ) : Prop :=
  ∀ g : G, ((List.range p).map fun i => (φ ^ i) g).prod = 1

/-- **Kourovka Problem 1.10.** The proposition that every soluble group $G$, finite or infinite, is
nilpotent if some automorphism $\varphi$ of $G$ of prime order $p$ is splitting with respect to $p$
and fixes only the identity.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.10 (Yu. M.
Gorchakov) (not read; unverified). -/
def regularSplittingAutSolubleNilpotent : Prop :=
  ∀ (G : Type) [Group G] (p : ℕ) (φ : MulAut G), p.Prime → orderOf φ = p → IsSplitting φ p →
    (∀ g : G, φ g = g → g = 1) → Group.IsSolvable G → Group.IsNilpotent G

/-- **Kourovka Problem 1.10 with fixed points allowed.** The proposition that every soluble group
$G$, finite or infinite, is nilpotent if some automorphism $\varphi$ of $G$ of prime order $p$ is
splitting with respect to $p$. Nothing is assumed about the elements that $\varphi$ fixes.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.10 (Yu. M.
Gorchakov) (not read; unverified). -/
def splittingAutSolubleNilpotent : Prop :=
  ∀ (G : Type) [Group G] (p : ℕ) (φ : MulAut G), p.Prime → orderOf φ = p → IsSplitting φ p →
    Group.IsSolvable G → Group.IsNilpotent G

universe u

variable {G H : Type*} [Group G] [Group H]

/-- For an endomorphism `φ` of a group, an element `g` and a natural number `n`, the product
`g * φ g * ⋯ * φ^[n - 1] g`, which is `1` when `n = 0`. -/
def partialProd (φ : G →* G) (n : ℕ) (g : G) : G :=
  ((List.range n).map fun i => φ^[i] g).prod

private theorem partialProd_zero (φ : G →* G) (g : G) : partialProd φ 0 g = 1 := rfl

private theorem partialProd_succ (φ : G →* G) (n : ℕ) (g : G) :
    partialProd φ (n + 1) g = partialProd φ n g * φ^[n] g :=
  List.prod_range_succ _ _

private theorem map_partialProd (q : H →* G) {ψ : H →* H} {φ : G →* G}
    (h : Function.Semiconj q ψ φ) (n : ℕ) (x : H) :
    q (partialProd ψ n x) = partialProd φ n (q x) := by
  induction n with
  | zero => exact map_one q
  | succ n ih => rw [partialProd_succ, partialProd_succ, map_mul, ih, (h.iterate_right n).eq]

private theorem partialProd_iterate (φ : G →* G) (n k : ℕ) (g : G) :
    partialProd φ n (φ^[k] g) = φ^[k] (partialProd φ n g) :=
  (map_partialProd ((show Monoid.End G from φ) ^ k)
    (fun x => (Function.Commute.iterate_self φ k).eq x) n g).symm

private theorem partialProd_add (φ : G →* G) (m n : ℕ) (g : G) :
    partialProd φ (m + n) g = partialProd φ m g * φ^[m] (partialProd φ n g) := by
  induction n with
  | zero => simp [partialProd_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, partialProd_succ, ih, partialProd_succ, iterate_map_mul,
      Function.iterate_add_apply, mul_assoc]

/-- If all products of `p` factors are trivial, a product of `k ≡ 1 (mod p)` factors is its first
factor. -/
private theorem partialProd_eq_self {p : ℕ} {φ : G →* G} (hφ : ∀ g, partialProd φ p g = 1)
    {k : ℕ} (hk : k % p = 1) (g : G) : partialProd φ k g = g := by
  have hmul (m : ℕ) : partialProd φ (p * m) g = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, partialProd_add, ih, hφ, iterate_map_one, mul_one]
  rw [← Nat.mod_add_div k p, hk, partialProd_add, hmul, iterate_map_one, mul_one]
  simp [partialProd]

private theorem map_partialProd_mul {M : Type*} [Monoid M] (ρ : G →* M)
    (hρ : ∀ x y, Commute (ρ x) (ρ y)) (φ : G →* G) (n : ℕ) (g h : G) :
    ρ (partialProd φ n (g * h)) = ρ (partialProd φ n g) * ρ (partialProd φ n h) := by
  induction n with
  | zero => simp [partialProd_zero]
  | succ n ih =>
    simp only [partialProd_succ, iterate_map_mul, map_mul, ih]
    exact (hρ _ _).mul_mul_mul_comm _ _

/-- For `0 < j < p`, the products of `j` factors have the same images as all of `G` under a
homomorphism with commuting values. -/
private theorem exists_map_partialProd_eq {M : Type*} [Monoid M] (ρ : G →* M)
    (hρ : ∀ x y, Commute (ρ x) (ρ y)) {p : ℕ} (hp : p.Prime) {φ : G →* G}
    (hφ : ∀ g, partialProd φ p g = 1) {j : ℕ} (hj : 0 < j) (hjp : j < p) (g : G) :
    ∃ c, ρ (partialProd φ j c) = ρ g := by
  have key (l : ℕ) : ∃ c, ρ (partialProd φ j c) = ρ (partialProd φ (j * l) g) := by
    induction l with
    | zero => exact ⟨1, by simp [partialProd]⟩
    | succ l ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * φ^[j * l] g, ?_⟩
      rw [map_partialProd_mul ρ hρ, hc, partialProd_iterate, ← map_mul, ← partialProd_add,
        Nat.mul_succ]
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.coprime_of_lt_prime hj.ne' hjp hp).symm hp.one_lt
  obtain ⟨c, hc⟩ := key m
  exact ⟨c, by rw [hc, partialProd_eq_self hφ hm]⟩

/-- Let `f 0 = 1, f 1, …, f n` be multiplicative functions from `G` to a ring with
`∑ i ≤ n, f i g * t i = 0` for all `g`, where `t 0 = 1`. If every value of `ρ` is a value of each of
`f 1, …, f n`, and commutes with all their values, then `(1 - ρ xₙ) * ⋯ * (1 - ρ x₁) = 0`. -/
private theorem foldl_one_sub_mul_eq_zero {R : Type*} [Ring R] (ρ : G → R) (f : ℕ → G → R)
    (t : ℕ → R) (n : ℕ) (hmul : ∀ i g h, f i (g * h) = f i g * f i h)
    (hcomm : ∀ i g h, Commute (f i g) (ρ h)) (h0 : ∀ g, f 0 g = 1) (ht : t 0 = 1)
    (hsurj : ∀ i, 0 < i → i ≤ n → ∀ g, ∃ c, f i c = ρ g)
    (hsum : ∀ g, ∑ i ∈ Finset.range (n + 1), f i g * t i = 0) (l : List G) (hl : l.length = n) :
    l.foldl (fun r x => (1 - ρ x) * r) 1 = 0 := by
  have key (l : List G) (hl : l.length ≤ n) : ∃ F : ℕ → R,
      (∀ g, ∑ i ∈ Finset.range (n + 1), f i g * F i * t i = 0) ∧
      (∀ i, 0 < i → i ≤ l.length → F i = 0) ∧ F 0 = l.foldl (fun r x => (1 - ρ x) * r) 1 := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨1, by simpa using hsum, fun _ hi h => absurd h hi.not_ge, rfl⟩
    | append_singleton l x ih =>
      rw [List.length_append, List.length_singleton] at hl ⊢
      obtain ⟨F, hF, hF0, hF1⟩ := ih (by lia)
      obtain ⟨c, hc⟩ := hsurj (l.length + 1) (by lia) hl x
      refine ⟨fun i => (f i c - ρ x) * F i, fun g => ?_, fun i hi hil => ?_, ?_⟩
      · calc
          _ = ∑ i ∈ Finset.range (n + 1),
                (f i (g * c) * F i * t i - ρ x * (f i g * F i * t i)) :=
            Finset.sum_congr rfl fun i _ => by
              simp only [hmul, sub_mul, mul_sub, ← mul_assoc, (hcomm i g x).eq]
          _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hF, hF, mul_zero, sub_zero]
      · dsimp only
        rcases Nat.lt_or_ge l.length i with h | h
        · obtain rfl : i = l.length + 1 := by lia
          rw [hc, sub_self, zero_mul]
        · rw [hF0 i hi h, mul_zero]
      · simp only [h0, hF1, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨F, hF, hF0, hF1⟩ := key l hl.le
  have h := hF 1
  rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, h0, ht, one_mul, mul_one, hF1] at h
  · exact h
  · intro i hi
    rw [hF0 (i + 1) (by lia) (by rw [hl]; exact Finset.mem_range.mp hi), mul_zero, zero_mul]

/-- The restriction of an endomorphism to an invariant subgroup. -/
private def restrictEnd (φ : G →* G) (N : Subgroup G) (hN : ∀ x ∈ N, φ x ∈ N) : N →* N :=
  (φ.domRestrict N).codRestrict N fun x => hN x x.2

open scoped IsMulCommutative in
/-- An invariant normal subgroup `L` of `G` that lies in the centre of the derived subgroup is
killed by commutation with any `p - 1` elements of `G`. -/
private theorem foldl_commutator_eq_one {p : ℕ} (hp : p.Prime) (φ : G →* G)
    (hφ : ∀ g, partialProd φ p g = 1) (L : Subgroup G) [L.Normal] (hφL : ∀ x ∈ L, φ x ∈ L)
    (hL : L ≤ commutator G) (hc : ⁅commutator G, L⁆ = ⊥) {a : G} (ha : a ∈ L)
    (l : List G) (hl : l.length = p - 1) : l.foldl (fun x y => ⁅x, y⁆) a = 1 := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hc
  have : IsMulCommutative L := Subgroup.le_centralizer_iff_isMulCommutative.mp (hL.trans hc)
  -- `ρ` is the action of `G` on `L` by conjugation and `T` that of `φ`, both written additively.
  let ρ : G →* AddMonoid.End (Additive L) := (MulEquiv.monoidEnd L).toMonoidHom.comp
    ((MulDistribMulAction.toMonoidEnd (ConjAct G) L).comp ConjAct.toConjAct.toMonoidHom)
  let T : AddMonoid.End (Additive L) := MulEquiv.monoidEnd L (restrictEnd φ L hφL)
  have coe_ρ (g : G) (x : Additive L) : ((ρ g x).toMul : G) = g * x.toMul * g⁻¹ := rfl
  have coe_T (i : ℕ) (x : Additive L) : (((T ^ i) x).toMul : G) = φ^[i] x.toMul :=
    (Function.Semiconj.iterate_right (f := fun x : Additive L => (x.toMul : G))
      (ga := T) (gb := φ) (fun _ => rfl) i).eq x
  have hcomm (x y : G) : Commute (ρ x) (ρ y) := by
    have h : ρ ⁅x, y⁆ = 1 := by
      ext z
      have hz := hc (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
      rw [coe_ρ, ← Subgroup.mem_centralizer_iff.mp hz _ z.toMul.2, mul_inv_cancel_right]
      rfl
    rw [commute_iff_eq, ← map_mul, ← map_mul, ← one_mul (ρ (y * x)), ← h, ← map_mul]
    congr 1
    group
  have hsum (g : G) : ∑ i ∈ Finset.range (p - 1 + 1), ρ (partialProd φ i g) * T ^ i = 0 := by
    have key (x : Additive L) (n : ℕ) :
        (((∑ i ∈ Finset.range n, ρ (partialProd φ i g) * T ^ i) x).toMul : G) *
          partialProd φ n g = partialProd φ n (x.toMul * g) := by
      induction n with
      | zero => simp [partialProd]
      | succ n ih =>
        have hadd : (((∑ i ∈ Finset.range (n + 1), ρ (partialProd φ i g) * T ^ i) x).toMul : G) =
            ((∑ i ∈ Finset.range n, ρ (partialProd φ i g) * T ^ i) x).toMul *
              (partialProd φ n g * φ^[n] x.toMul * (partialProd φ n g)⁻¹) := by
          rw [Finset.sum_range_succ, ← coe_T]
          rfl
        rw [hadd, partialProd_succ, partialProd_succ, ← ih, iterate_map_mul]
        group
    rw [Nat.sub_add_cancel hp.one_le]
    ext x
    have h := key x p
    rw [hφ, hφ, mul_one] at h
    exact h
  have h := foldl_one_sub_mul_eq_zero ρ (fun i g => ρ (partialProd φ i g)) (fun i => T ^ i) (p - 1)
    (fun i g h => map_partialProd_mul ρ hcomm φ i g h) (fun _ _ _ => hcomm _ _)
    (fun _ => map_one ρ) (pow_zero T)
    (fun i hi hip g => exists_map_partialProd_eq ρ hcomm hp hφ hi (by have := hp.pos; lia) g)
    hsum l hl
  let a' : Additive L := Additive.ofMul ⟨a, ha⟩
  have hfold (l : List G) : (((l.foldl (fun r x => (1 - ρ x) * r) 1) a').toMul : G) =
      l.foldl (fun x y => ⁅x, y⁆) a := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l y ih =>
      have hsub (z : Additive L) : ((z - ρ y z).toMul : G) = ⁅(z.toMul : G), y⁆ := by
        rw [toMul_sub, Subgroup.coe_div, coe_ρ, commutatorElement_def, div_eq_mul_inv]
        group
      rw [List.foldl_append, List.foldl_append, ← ih, List.foldl_cons, List.foldl_nil, sub_mul,
        one_mul]
      exact hsub _
  rw [← hfold, h]
  rfl

/-- Commutation with `(p - 1) * k + 1` elements maps `G` into the `k`-th term, counted from `0`, of
the lower central series of its derived subgroup. -/
private theorem foldl_commutator_mem_lowerCentralSeries {p : ℕ} (hp : p.Prime) (φ : G →* G)
    (hφ : ∀ g, partialProd φ p g = 1) (k : ℕ) (x : G) (l : List G)
    (hl : l.length = (p - 1) * k + 1) :
    l.foldl (fun x y => ⁅x, y⁆) x ∈ (commutator G).lowerCentralSeries k := by
  induction k generalizing l with
  | zero =>
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hl
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  | succ k ih =>
    let N (i : ℕ) : Subgroup G := (commutator G).lowerCentralSeries i
    have hN (i : ℕ) : (N i).map φ ≤ N i := by
      rw [Subgroup.map_lowerCentralSeries, map_commutator_eq]
      exact Subgroup.lowerCentralSeries_mono i (Subgroup.commutator_mono le_top le_top)
    let q := QuotientGroup.mk' (N (k + 1))
    have hq : (commutator G).map q = commutator (G ⧸ N (k + 1)) :=
      map_commutator_of_surjective (QuotientGroup.mk'_surjective _)
    let ψ : G ⧸ N (k + 1) →* G ⧸ N (k + 1) :=
      QuotientGroup.map _ _ φ (Subgroup.map_le_iff_le_comap.mp (hN (k + 1)))
    rw [← List.take_append_drop ((p - 1) * k + 1) l, List.foldl_append]
    have ha := ih (l.take ((p - 1) * k + 1)) (by rw [List.length_take]; lia)
    generalize (l.take ((p - 1) * k + 1)).foldl (fun x y => ⁅x, y⁆) x = a at ha ⊢
    refine (QuotientGroup.eq_one_iff _).mp (?_ : q _ = 1)
    rw [← List.foldl_hom (g₂ := fun x y => ⁅x, q y⁆) q
      fun x y => (map_commutatorElement q x y).symm, ← List.foldl_map]
    refine foldl_commutator_eq_one hp ψ (fun g => ?_) ((N k).map q) ?_ ?_ ?_
      (Subgroup.mem_map_of_mem q ha) _ ?_
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
      rw [← map_partialProd q (fun _ => rfl), hφ, map_one]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨φ x, hN k (Subgroup.mem_map_of_mem φ hx), rfl⟩
    · exact (Subgroup.map_mono (Subgroup.lowerCentralSeries_le_self _ k)).trans hq.le
    · rw [← hq, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk',
        Subgroup.commutator_comm]
      rfl
    · rw [List.length_map, List.length_drop, hl]
      lia

theorem isNilpotent_of_derivedSeries_eq_bot {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ {G : Type u} [Group G] (φ : G →* G), (∀ g, partialProd φ p g = 1) →
      Subgroup.derivedSeries G n = ⊥ → Group.IsNilpotent G := by
  induction n with
  | zero =>
    intro G _ φ _ hG
    have := Subgroup.subsingleton_iff.mp (subsingleton_of_bot_eq_top hG.symm)
    infer_instance
  | succ n ih =>
    intro G _ φ hφ hG
    have hN : Group.IsNilpotent (commutator G) := by
      have hinv (x : G) (hx : x ∈ commutator G) : φ x ∈ commutator G :=
        (map_commutator_eq φ).trans_le (Subgroup.commutator_mono le_top le_top)
          (Subgroup.mem_map_of_mem φ hx)
      refine ih (restrictEnd φ _ hinv) (fun x => Subtype.ext ?_) ?_
      · exact (map_partialProd (Subgroup.subtype _) (fun _ => rfl) p x).trans (hφ x)
      · have key (k : ℕ) : (Subgroup.derivedSeries (commutator G) k).map
            (Subgroup.subtype _) = Subgroup.derivedSeries G (k + 1) := by
          induction k with
          | zero => simp [← MonoidHom.range_eq_map]
          | succ k ih => rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]; rfl
        rw [← Subgroup.map_subtype_inj, key, hG, Subgroup.map_bot]
    obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries _).mp hN
    refine ⟨⟨(p - 1) * c + 1, ?_⟩⟩
    rw [upperCentralSeries_eq_top_iff_left_normed_commutator_eq_one]
    intro x l hl
    have h := foldl_commutator_mem_lowerCentralSeries hp φ hφ c x l hl
    rwa [hc, Subgroup.mem_bot] at h

/--
**Soluble groups with a fixed-point-free splitting automorphism of prime order are nilpotent.** Let
$G$ be a soluble group, finite or infinite, and let $\varphi$ be an automorphism of $G$ of prime
order $p$ that fixes only the identity and satisfies
$g\,\varphi(g)\,\varphi^2(g) \cdots \varphi^{p-1}(g) = 1$ for every $g \in G$. Then $G$ is
nilpotent. This answers Kourovka Problem 1.10 affirmatively.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 1.10 (Yu. M.
Gorchakov) (not read; unverified); resolution: E. I. Khukhro, Algebra and Logic 17 (1978), 402-406
(not read; unverified); E. I. Khukhro, Algebra and Logic 19 (1980), 77-84 (not read; unverified).
-/
theorem regularSplittingAutSolubleNilpotent_holds :
    regularSplittingAutSolubleNilpotent := by
  intro G _ p φ hp _ hφ _ hG
  obtain ⟨n, hn⟩ := hG
  refine isNilpotent_of_derivedSeries_eq_bot hp n φ.toMonoidHom (fun g => ?_) hn
  have hpow (i : ℕ) : (φ ^ i) g = φ^[i] g := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Function.iterate_succ_apply', MulAut.mul_apply, ih]
  have h := hφ g
  simp only [hpow] at h
  exact h

end MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10Wanted
