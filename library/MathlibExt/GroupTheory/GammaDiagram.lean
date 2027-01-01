/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Local and global realisation of lower central quotients

For a group $K$, write $L_0(K)=K$ and $L_{i+1}(K)=[L_i(K),K]$. Suppose that each map
from level $i+1$ to level $i$ in a tower of groups presents its target as the quotient of
its domain by $L_i$. Must there be a single group $H$ giving the entire tower, with level
$i$ equal up to compatible isomorphism to $H/L_i(H)$? The theorem gives a counterexample.

Source: Yu. I. Merzlyakov (question of J. W. Grossman), in E. I. Khukhro and V. D. Mazurov
(eds.), Kourovka Notebook, 21st issue, Archive of Solved Problems, Problem 6.36
(not read; unverified). UnsolvedMath record UM-00700381 (`KOU-6.36`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.GammaDiagramNilpotentCompletionKourovka6Problem36Wanted

@[expose] public section

/--
The proposition that there is a sequence of groups $D_i$ with maps $f_i:D_{i+1}\to D_i$
for $i\ge 0$ satisfying both conditions below. For a group $K$ set $L_0(K)=K$ and
$L_{i+1}(K)=[L_i(K),K]$.

* Each $f_i$ is an onto homomorphism with $\ker f_i=L_i(D_{i+1})$.
* No group $H$ admits isomorphisms $e_i:D_i\to H/L_i(H)$ under which every $f_i$ sends
  the coset of each $x\in H$ at level $i+1$ to its coset at level $i$.

Source: Yu. I. Merzlyakov (question of J. W. Grossman), in E. I. Khukhro and V. D. Mazurov
(eds.), Kourovka Notebook, 21st issue, Archive of Solved Problems, Problem 6.36
(not read; unverified).
-/
def existsGammaDiagramNotNilpotentCompletion : Prop :=
  ∃ (D : ℕ → Type) (_ : ∀ i, Group (D i)) (f : ∀ i, D (i + 1) →* D i),
    (∀ i, Function.Surjective (f i)) ∧
    (∀ i, (f i).ker = (⊤ : Subgroup (D (i + 1))).lowerCentralSeries i) ∧
    ¬ ∃ (H : Type) (_ : Group H) (e : ∀ i, D i ≃* H ⧸ (⊤ : Subgroup H).lowerCentralSeries i),
        ∀ (i : ℕ) (x : H), e i (f i ((e (i + 1)).symm (QuotientGroup.mk x))) = QuotientGroup.mk x

end

open scoped commutatorElement
open Subgroup

private abbrev lcs (G : Type) [Group G] := (⊤ : Subgroup G).lowerCentralSeries

private structure Blocks (B : ℕ → Type) [∀ n, Group (B n)] where
  z : ∀ n, B n
  U : ∀ n, Subgroup (B n)
  z_mem : ∀ n, z n ∈ U n
  abelian : ∀ n, ∀ x ∈ U n, ∀ y ∈ U n, Commute x y
  derived : ∀ n, lcs (B n) 1 ≤ U n
  exponent : ∀ n, ∀ x ∈ lcs (B n) 1, x ^ 2 = 1
  deep : ∀ n, z n ^ 2 ∈ lcs (B n) (n + 1)
  nontrivial : ∀ n, z n ^ 2 ≠ 1
  terminates : ∀ n, lcs (B n) (n + 2) = ⊥

namespace Shift

open SemidirectProduct Function

variable {M : Type} [CommGroup M] (d : M →* M)

private theorem automorphism (k : ℕ) (nil : ∀ x, d^[k] x = 1) :
    ∃ a : MulAut M, ∀ x, a x = d x * x := by
  let f := d * MonoidHom.id M
  have hf (x : M) : f x = d x * x := rfl
  have aux (i : ℕ) (x : M) (h : d^[i] x = 1) : (f x = 1 → x = 1) ∧ x ∈ f.range := by
    induction i generalizing x with
    | zero =>
      change x = 1 at h
      subst x
      exact ⟨fun _ => rfl, one_mem _⟩
    | succ i ih =>
      obtain ⟨hi, hs⟩ := ih (d x) h
      constructor
      · intro hx
        have hd := hi (by rw [hf, ← map_mul, ← hf, hx, map_one])
        simpa [hf, hd] using hx
      · exact (mul_mem_cancel_left hs).mp (show d x * x ∈ f.range from ⟨x, rfl⟩)
  have inj : Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    exact fun x hx => (aux k x (nil x)).1 hx
  exact ⟨MulEquiv.ofBijective f ⟨inj, fun x => (aux k x (nil x)).2⟩, hf⟩

variable (a : MulAut M) (ha : ∀ x, a x = d x * x)

private abbrev action := zpowersHom (MulAut M) a

private abbrev extension := M ⋊[action a] Multiplicative ℤ

private def layer (i : ℕ) : Subgroup (extension a) :=
  (MonoidHom.mk' (fun x => (inl (d^[i] x) : extension a))
    fun x y => by rw [iterate_map_mul, map_mul]).range

private theorem bracket (x y : extension a) :
    ⁅x, y⁆ = inl ((action a x.right y.left / y.left) / (action a y.right x.left / x.left)) := by
  apply mul_right_cancel (b := y * x)
  rw [commutatorElement_def, mul_assoc _ x⁻¹, ← mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  apply SemidirectProduct.ext
  · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply]
    rw [div_div_div_eq, div_mul_cancel, mul_comm]
  · rw [mul_right, mul_right, right_inl, one_mul, mul_right, mul_comm]

include ha

private theorem difference (k : ℤ) (x : M) : (a ^ k) x / x ∈ d.range := by
  have step (j : ℤ) : (a ^ (j + 1)) x / x = d ((a ^ j) x) * ((a ^ j) x / x) := by
    rw [add_comm j, zpow_one_add, MulAut.mul_apply, ha, mul_div_assoc]
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih => rw [step]; exact mul_mem ⟨_, rfl⟩ ih
  | pred j ih =>
    have h := step (-(j : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [h] at ih
    exact (mul_mem_cancel_left (show d _ ∈ d.range from ⟨_, rfl⟩)).mp ih

private theorem iterated_difference (k : Multiplicative ℤ) (i : ℕ) (x : M) :
    inl (action a k (d^[i] x) / d^[i] x) ∈ layer d a (i + 1) := by
  have hc : Function.Commute (action a k) d := by
    intro y
    have h : action a k (a y) = a (action a k y) :=
      DFunLike.congr_fun ((Commute.refl a).zpow_left k.toAdd).eq y
    rw [ha, ha, map_mul] at h
    exact mul_right_cancel h
  obtain ⟨y, hy⟩ : action a k x / x ∈ d.range := difference d a ha k.toAdd x
  refine ⟨y, ?_⟩
  change inl (d^[i] (d y)) = _
  rw [hy, iterate_map_div, (hc.iterate_right i) x]

private theorem upper (i : ℕ) : lcs (extension a) (i + 1) ≤ layer d a (i + 1) := by
  induction i with
  | zero =>
    apply commutator_le.mpr
    intro x _ y _
    rw [bracket, map_div]
    exact div_mem (iterated_difference d a ha x.right 0 y.left)
      (iterated_difference d a ha y.right 0 x.left)
  | succ i ih =>
    apply commutator_le.mpr
    intro x hx y _
    obtain ⟨v, rfl⟩ := ih hx
    change ⁅(inl (d^[i + 1] v) : extension a), y⁆ ∈ _
    rw [bracket, right_inl, map_one, MulAut.one_apply, div_self', one_div, left_inl, map_inv]
    exact inv_mem (iterated_difference d a ha y.right (i + 1) v)

private theorem lower (i : ℕ) (x : M) : inl (d^[i] x) ∈ lcs (extension a) i := by
  induction i with
  | zero => exact mem_top _
  | succ i ih =>
    let g : Multiplicative ℤ := Multiplicative.ofAdd 1
    have hg : action a g = a := zpow_one a
    have h := commutator_mem_commutator (mem_top (inr g : extension a)) ih
    rw [commutator_comm, bracket, left_inr, right_inr, right_inl, left_inl, hg, ha,
      mul_div_cancel_right, map_one, div_one, div_one] at h
    rw [iterate_succ_apply']
    exact h

end Shift

namespace Block

open Multiplicative Function SemidirectProduct

private abbrev A := Multiplicative (ZMod 4 × (ℕ → ZMod 2))

private def double (u : ZMod 2) : ZMod 4 := if u = 0 then 0 else 2

private def shift (n : ℕ) : A →* A :=
  MonoidHom.mk' (fun x : A => ofAdd (double (x.toAdd.2 0),
    fun j => if j < n then x.toAdd.2 (j + 1) else 0)) fun x y => by
    apply toAdd.injective
    apply Prod.ext
    · exact (show ∀ a b, double (a + b) = double a + double b by decide)
        (x.toAdd.2 0) (y.toAdd.2 0)
    · funext j
      change (if j < n then x.toAdd.2 (j + 1) + y.toAdd.2 (j + 1) else 0) =
        (if j < n then x.toAdd.2 (j + 1) else 0) + (if j < n then y.toAdd.2 (j + 1) else 0)
      split <;> simp

private theorem square (n : ℕ) (x : A) : shift n x ^ 2 = 1 := by
  rw [sq]
  apply toAdd.injective
  apply Prod.ext
  · exact (show ∀ u, double u + double u = 0 by decide) (x.toAdd.2 0)
  · funext j
    exact (show ∀ u : ZMod 2, u + u = 0 by decide) ((shift n x).toAdd.2 j)

private theorem tail (n i : ℕ) (x : A) (j : ℕ) :
    ((shift n)^[i] x).toAdd.2 j = if i = 0 ∨ j + i ≤ n then x.toAdd.2 (j + i) else 0 := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply']
    change (if j < n then ((shift n)^[i] x).toAdd.2 (j + 1) else 0) = _
    rw [ih, show j + 1 + i = j + (i + 1) by omega]
    by_cases h : j < n
    · rw [ite_eq_left h]
      simp only [show i = 0 ∨ j + (i + 1) ≤ n ↔ i.succ = 0 ∨ j + i.succ ≤ n by omega]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

private theorem last (n : ℕ) (x : A) :
    (shift n)^[n + 1] x = ofAdd (double (x.toAdd.2 n), 0) := by
  apply toAdd.injective
  apply Prod.ext
  · rw [iterate_succ_apply']
    change double (((shift n)^[n] x).toAdd.2 0) = double (x.toAdd.2 n)
    simp [tail]
  · funext j
    rw [tail]
    exact ite_eq_right (by omega)

private theorem nil (n : ℕ) (x : A) : (shift n)^[n + 2] x = 1 := by
  rw [iterate_succ_apply, last]
  change ofAdd (double (if n < n then x.toAdd.2 (n + 1) else 0), (0 : ℕ → ZMod 2)) = (1 : A)
  rw [ite_eq_right (lt_irrefl n)]
  rfl

private def root : A := ofAdd (1, 0)

private theorem root_sq (n : ℕ) : root ^ 2 = (shift n)^[n + 1] (ofAdd (0, fun _ => 1)) := by
  rw [last, sq]
  rfl

private theorem root_nontrivial : root ^ 2 ≠ 1 := by
  rw [sq]
  intro h
  exact (show (1 : ZMod 4) + 1 ≠ 0 by decide) (congrArg (fun x : A => x.toAdd.1) h)

end Block

open Block Shift SemidirectProduct in
private theorem blocks_exist : ∃ (B : ℕ → Type) (_ : ∀ n, Group (B n)), Nonempty (Blocks B) := by
  choose a ha using fun n => automorphism (shift n) (n + 2) (nil n)
  let B := fun n => extension (a n)
  refine ⟨B, inferInstance, ⟨{
    z := fun _ => inl root
    U := fun n => (inl : A →* B n).range
    z_mem := fun _ => ⟨_, rfl⟩
    abelian := ?_
    derived := ?_
    exponent := ?_
    deep := ?_
    nontrivial := ?_
    terminates := ?_
  }⟩⟩
  · rintro n _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact (Commute.all x y).map _
  · intro n x hx
    obtain ⟨y, rfl⟩ := upper _ _ (ha n) 0 hx
    exact ⟨shift n y, rfl⟩
  · intro n x hx
    obtain ⟨y, rfl⟩ := upper _ _ (ha n) 0 hx
    change (inl (shift n y) : B n) ^ 2 = 1
    rw [← map_pow, square, map_one]
  · intro n
    rw [← map_pow, root_sq n]
    exact lower _ _ (ha n) _ _
  · intro n
    rw [← map_pow, ← map_one (inl : A →* B n)]
    exact inl_injective.ne root_nontrivial
  · intro n
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := upper _ _ (ha n) (n + 1) hx
    change (inl ((shift n)^[n + 2] y) : B n) = 1
    rw [nil, map_one]

namespace Blocks

variable {B : ℕ → Type} [∀ n, Group (B n)] (b : Blocks B)

private def restricted : Subgroup (∀ n, B n) where
  carrier := {x | ∃ m, ∀ n ≥ m, x n ∈ zpowers (b.z n)}
  one_mem' := ⟨0, fun _ _ => one_mem _⟩
  mul_mem' := by
    rintro x y ⟨j, hx⟩ ⟨k, hy⟩
    exact ⟨max j k, fun n h => mul_mem (hx n (le_of_max_le_left h)) (hy n (le_of_max_le_right h))⟩
  inv_mem' := by
    rintro x ⟨m, hx⟩
    exact ⟨m, fun n h => inv_mem (hx n h)⟩

private def coord (n : ℕ) : b.restricted →* B n where
  toFun x := x.val n
  map_one' := rfl
  map_mul' _ _ := rfl

private def level (i : ℕ) : Subgroup b.restricted :=
  ⨅ n : ℕ, (lcs (B n) i).comap (b.coord n)

private instance levelNormal (i : ℕ) : (b.level i).Normal := by
  unfold level
  exact normal_iInf_normal fun _ => inferInstance

private theorem level_le (i : ℕ) : b.level (i + 1) ≤ b.level i := by
  exact iInf_mono fun n => comap_mono ((⊤ : Subgroup (B n)).lowerCentralSeries_antitone
    (Nat.le_succ i))

private abbrev stage (i : ℕ) := b.restricted ⧸ b.level i

private def step (i : ℕ) : b.stage (i + 1) →* b.stage i :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by rw [comap_id]; exact b.level_le i)

private theorem onto (i : ℕ) : Function.Surjective (b.step i) := by
  rintro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (b.level i) x
  exact ⟨QuotientGroup.mk g, rfl⟩

private theorem mem_level {i : ℕ} {x : b.restricted} :
    x ∈ b.level i ↔ ∀ n, b.coord n x ∈ lcs (B n) i := mem_iInf

private theorem lcs_map_le {G K : Type} [Group G] [Group K] (f : G →* K) (i : ℕ) :
    (lcs G i).map f ≤ lcs K i := by
  rw [lcs, map_lowerCentralSeries]
  exact lowerCentralSeries_mono i le_top

private def single (m : ℕ) : B m →* b.restricted :=
  (MonoidHom.mulSingle B m).codRestrict b.restricted fun x => by
    refine ⟨m + 1, fun n hn => ?_⟩
    change Pi.mulSingle m x n ∈ zpowers (b.z n)
    rw [Pi.mulSingle_eq_of_ne (Nat.ne_of_gt hn)]
    exact one_mem _

private theorem truncate {i : ℕ} {x : b.restricted} (hx : x ∈ b.level i) (m : ℕ) :
    ∃ y ∈ lcs b.restricted i, ∀ n, b.coord n y = if n < m then b.coord n x else 1 := by
  induction m with
  | zero => exact ⟨1, one_mem _, fun n => by simp⟩
  | succ m ih =>
    obtain ⟨y, hy, ey⟩ := ih
    have hs := lcs_map_le (b.single m) i (mem_map.mpr
      ⟨b.coord m x, b.mem_level.mp hx m, rfl⟩)
    refine ⟨y * b.single m (b.coord m x), mul_mem hy hs, fun n => ?_⟩
    rw [map_mul, ey]
    change _ * Pi.mulSingle m (b.coord m x) n = _
    by_cases h : n = m
    · subst n
      simp
    · rw [Pi.mulSingle_eq_of_ne h, mul_one]
      simp only [show n < m + 1 ↔ n < m by omega]

private theorem deep_tail (n : ℕ) (x : B n) (hx : x ∈ zpowers (b.z n))
    (h : x ∈ lcs (B n) 1) : x ∈ lcs (B n) (n + 1) := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  have hp (a : ℤ) : b.z n ^ (2 * a) ∈ lcs (B n) (n + 1) := by
    rw [zpow_mul, show b.z n ^ (2 : ℤ) = b.z n ^ (2 : ℕ) by simp]
    exact zpow_mem (b.deep n) a
  rcases Int.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [← two_mul]; exact hp a
  · rw [zpow_add, zpow_one] at h
    have ha := (⊤ : Subgroup (B n)).lowerCentralSeries_antitone
      (show 1 ≤ n + 1 by omega) (hp a)
    exact (b.nontrivial n (b.exponent n _ ((mul_mem_cancel_left ha).mp h))).elim

private theorem approximate {i : ℕ} {x : b.restricted} (hx : x ∈ b.level i) :
    ∃ y ∈ lcs b.restricted i, QuotientGroup.mk' (b.level (i + 1)) y = QuotientGroup.mk x := by
  cases i with
  | zero => exact ⟨x, mem_top _, rfl⟩
  | succ i =>
    obtain ⟨m, hm⟩ := x.property
    obtain ⟨y, hy, ey⟩ := b.truncate hx (max m (i + 1))
    refine ⟨y, hy, QuotientGroup.eq.mpr (b.mem_level.mpr fun n => ?_)⟩
    rw [map_mul, map_inv, ey]
    split
    · rw [inv_mul_cancel]; exact one_mem _
    · rename_i hn
      rw [inv_one, one_mul]
      have h := (⊤ : Subgroup (B n)).lowerCentralSeries_antitone
        (show 1 ≤ i + 1 by omega) (b.mem_level.mp hx n)
      exact (⊤ : Subgroup (B n)).lowerCentralSeries_antitone
        (show i + 1 + 1 ≤ n + 1 by omega) (b.deep_tail n _ (hm n (by omega)) h)

private theorem step_ker (i : ℕ) : (b.step i).ker = lcs (b.stage (i + 1)) i := by
  let p := QuotientGroup.mk' (b.level (i + 1))
  have heq : (lcs b.restricted i).map p = lcs (b.stage (i + 1)) i := by
    rw [lcs, map_lowerCentralSeries, map_top_of_surjective p (QuotientGroup.mk'_surjective _)]
  rw [step, QuotientGroup.ker_map, comap_id, ← heq]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact b.approximate hx
  · apply map_mono
    exact le_iInf fun n => map_le_iff_le_comap.mp (lcs_map_le (b.coord n) i)

private def project (n : ℕ) : b.stage (n + 2) →* B n :=
  QuotientGroup.lift _ (b.coord n) fun x hx => by
    have h := b.mem_level.mp hx n
    rw [b.terminates, mem_bot] at h
    exact h

private theorem eventually_one {H : Type} [Group H] (p : ∀ n, H →* B n)
    (hp : ∀ x, ∃ m, ∀ n ≥ m, p n x ∈ b.U n) (x : H) (hx : x ∈ lcs H 1) :
    ∃ m, ∀ n ≥ m, p n x = 1 := by
  let K : Subgroup H := {
    carrier := {g | ∃ m, ∀ n ≥ m, p n g = 1}
    one_mem' := ⟨0, fun n _ => map_one _⟩
    mul_mem' := by
      rintro a c ⟨j, ha⟩ ⟨k, hc⟩
      refine ⟨max j k, fun n h => ?_⟩
      rw [map_mul, ha n (le_of_max_le_left h), hc n (le_of_max_le_right h), one_mul]
    inv_mem' := by
      rintro a ⟨j, ha⟩
      exact ⟨j, fun n h => by rw [map_inv, ha n h, inv_one]⟩ }
  suffices lcs H 1 ≤ K from this hx
  apply commutator_le.mpr
  intro a _ c _
  obtain ⟨j, ha⟩ := hp a
  obtain ⟨k, hc⟩ := hp c
  refine ⟨max j k, fun n h => ?_⟩
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact b.abelian n _ (ha n (le_of_max_le_left h)) _ (hc n (le_of_max_le_right h))

private theorem obstruction (H : Type) [Group H] (q : ∀ i, H →* b.stage i)
    (surj : Function.Surjective (q 1)) (ker : (q 1).ker = lcs H 1)
    (compat : ∀ i x, b.step i (q (i + 1) x) = q i x) : False := by
  let p := fun n => (b.project n).comp (q (n + 2))
  have down (x : H) (g : b.restricted) (i : ℕ) (h : q (i + 1) x = QuotientGroup.mk g) :
      q 1 x = QuotientGroup.mk g := by
    induction i with
    | zero => exact h
    | succ i ih => exact ih ((compat (i + 1) x).symm.trans (congrArg (b.step (i + 1)) h))
  have lift (x : H) (g : b.restricted) (h : q 1 x = QuotientGroup.mk g) (n : ℕ) :
      (b.coord n g)⁻¹ * p n x ∈ lcs (B n) 1 := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (b.level (n + 2)) (q (n + 2) x)
    have eq := h.symm.trans (down x y (n + 1) hy.symm)
    have hm := b.mem_level.mp (QuotientGroup.eq.mp eq) n
    rw [map_mul, map_inv] at hm
    unfold p
    rw [MonoidHom.comp_apply, ← hy]
    exact hm
  have hp (x : H) : ∃ m, ∀ n ≥ m, p n x ∈ b.U n := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (b.level 1) (q 1 x)
    obtain ⟨m, hm⟩ := g.property
    refine ⟨m, fun n hn => ?_⟩
    have h : b.coord n g ∈ b.U n := zpowers_le.mpr (b.z_mem n) (hm n hn)
    exact (mul_mem_cancel_left (inv_mem h)).mp (b.derived n (lift x g hg.symm n))
  let z : b.restricted := ⟨b.z, 0, fun n _ => mem_zpowers _⟩
  obtain ⟨x, hx⟩ := surj (QuotientGroup.mk z)
  have hx2 : x ^ 2 ∈ lcs H 1 := by
    rw [← ker, MonoidHom.mem_ker, map_pow, hx, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    apply b.mem_level.mpr
    intro n
    rw [map_pow]
    exact (⊤ : Subgroup (B n)).lowerCentralSeries_antitone (by omega : 1 ≤ n + 1) (b.deep n)
  obtain ⟨n, hn⟩ := b.eventually_one p hp _ hx2
  have h := hn n le_rfl
  rw [map_pow] at h
  have hm : (b.z n)⁻¹ * p n x ∈ lcs (B n) 1 := lift x z hx n
  have hc := b.abelian n _ (b.z_mem n) _ (b.derived n hm)
  have he := hc.mul_pow 2
  rw [mul_inv_cancel_left, b.exponent n _ hm, mul_one, h] at he
  exact b.nontrivial n he.symm

private theorem diagram : existsGammaDiagramNotNilpotentCompletion := by
  obtain ⟨B, inst, b⟩ := blocks_exist
  obtain ⟨b⟩ := b
  refine ⟨b.stage, inferInstance, b.step, b.onto, b.step_ker, ?_⟩
  rintro ⟨H, instH, e, he⟩
  let q := fun i => (e i).symm.toMonoidHom.comp (QuotientGroup.mk' (lcs H i))
  apply b.obstruction H q ((e 1).symm.surjective.comp (QuotientGroup.mk'_surjective _))
  · ext x
    change (e 1).symm (QuotientGroup.mk x) = 1 ↔ x ∈ lcs H 1
    rw [map_eq_one_iff _ (e 1).symm.injective, QuotientGroup.eq_one_iff]
  · intro i x
    apply (e i).injective
    exact (he i x).trans ((e i).apply_symm_apply _).symm

end Blocks

/--
A tower can have the prescribed kernels at every step and still fail to come from one group.
More precisely, put $L_0(K)=K$ and $L_{i+1}(K)=[L_i(K),K]$ for a group $K$. There exist groups
$D_i$ and surjective homomorphisms $f_i:D_{i+1}\to D_i$ for $i\ge 0$ with
$\ker f_i=L_i(D_{i+1})$ for which no group $H$ has isomorphisms $D_i\cong H/L_i(H)$ carrying
all the $f_i$ to the canonical quotient maps.

Sources:
- Yu. I. Merzlyakov (question of J. W. Grossman), in E. I. Khukhro and V. D. Mazurov (eds.),
  Kourovka Notebook, 21st issue, Archive of Solved Problems, Problem 6.36 (not read; unverified).
- N. S. Romanovskii, Example of a γ-diagram of groups which is not a nilpotent completion diagram,
  Sibirsk. Mat. Zh. 26, no. 4 (1985), 194-195 (Russian), zbMATH review Zbl 0603.20023,
  https://zbmath.org/?q=an:0603.20023.
-/
public theorem existsGammaDiagramNotNilpotentCompletion_holds :
    existsGammaDiagramNotNilpotentCompletion := Blocks.diagram

end MathlibExt.GroupTheory.GammaDiagramNilpotentCompletionKourovka6Problem36Wanted
