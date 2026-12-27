/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Domains.Biology.ComputationalBiology.RearrangementWalkLikelihood
public import WantedExt.GraphTheory.AMR11Problem33Wanted

@[expose] public section

open MathlibExt.GraphTheory.AMR11Problem33Wanted.AMR11Q33
open Domains.Biology.ComputationalBiology.RearrangementWalkLikelihood

universe u

namespace WantedExt.GroupTheory.BurntPancakeGraphWanted

abbrev SignedPermGroup (n : ℕ) : Type :=
  (Fin n → Multiplicative (ZMod 2)) ⋊[mulAutArrow] (Equiv.Perm (Fin n))

instance (n : ℕ) : Group (SignedPermGroup n) := inferInstance

instance (n : ℕ) : DecidableEq (SignedPermGroup n) := inferInstance

instance (n : ℕ) : Fintype (SignedPermGroup n) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

theorem prefixRevIdx_lt (n k : ℕ) (i : Fin n) (h : i.val < k) (hk : k ≤ n) :
    k - 1 - i.val < n := by omega

def prefixRevFun (n k : ℕ) (hk : k ≤ n) (i : Fin n) : Fin n :=
  if h : i.val < k then ⟨k - 1 - i.val, prefixRevIdx_lt n k i h hk⟩ else i

theorem prefixRevFun_val (n k : ℕ) (hk : k ≤ n) (i : Fin n) :
    (prefixRevFun n k hk i).val = if i.val < k then k - 1 - i.val else i.val := by
  unfold prefixRevFun
  split
  · rfl
  · rfl

theorem prefixRevFun_involutive (n k : ℕ) (hk : k ≤ n) (i : Fin n) :
    prefixRevFun n k hk (prefixRevFun n k hk i) = i := by
  apply Fin.ext
  rw [prefixRevFun_val, prefixRevFun_val]
  by_cases h : i.val < k
  · simp only [h, ite_true]
    by_cases h2 : k - 1 - i.val < k <;> simp [h2] <;> omega
  · simp [h]

def prefixRevPerm (n k : ℕ) (hk : k ≤ n) : Equiv.Perm (Fin n) :=
  ⟨prefixRevFun n k hk, prefixRevFun n k hk,
   prefixRevFun_involutive n k hk, prefixRevFun_involutive n k hk⟩

def prefixRevSigns (n k : ℕ) (i : Fin n) : Multiplicative (ZMod 2) :=
  if i.val < k then Multiplicative.ofAdd 1 else 1

def signedPrefixReversal (n k : ℕ) (hk : k ≤ n) : SignedPermGroup n :=
  ⟨prefixRevSigns n k, prefixRevPerm n k hk⟩

def burntPancakeGens (n : ℕ) : Finset (SignedPermGroup n) :=
  Finset.image
    (fun j : Fin n => signedPrefixReversal n (j.val + 1) (Nat.succ_le_of_lt j.isLt))
    Finset.univ

theorem exists_word {G : Type u} [Group G] [DecidableEq G] {k : ℕ}
    (Γ : RegularCayleyGraph G k) (g : G) :
    ∃ m : ℕ, ∃ w : Fin m → Γ.gen, wordProd w = g := by
  obtain ⟨l, hmem, hprod⟩ := Γ.connected g
  refine ⟨l.length, fun i => ⟨l.get i, hmem _ (List.get_mem l i)⟩, ?_⟩
  simp only [wordProd]
  rw [show (fun i => ((⟨l.get i, hmem _ (List.get_mem l i)⟩ : Γ.gen) : G)) = l.get
    from rfl, List.ofFn_get, hprod]

noncomputable def cayleyDiameter {G : Type u} [Group G] [DecidableEq G] [Fintype G]
    {k : ℕ} (Γ : RegularCayleyGraph G k) : ℕ :=
  Finset.sup Finset.univ (fun g =>
    @Nat.find (fun m => ∃ w : Fin m → Γ.gen, wordProd w = g)
      (fun _m => Classical.propDecidable _) (exists_word Γ g))

section Generation

variable {n : ℕ}

theorem prefixRevPerm_apply (k : ℕ) (hk : k ≤ n) (i : Fin n) :
    prefixRevPerm n k hk i = prefixRevFun n k hk i := rfl

theorem prefixRevPerm_mul_self (k : ℕ) (hk : k ≤ n) :
    prefixRevPerm n k hk * prefixRevPerm n k hk = 1 :=
  Equiv.ext fun i => prefixRevFun_involutive n k hk i

theorem prefixRevPerm_inv (k : ℕ) (hk : k ≤ n) :
    (prefixRevPerm n k hk)⁻¹ = prefixRevPerm n k hk :=
  inv_eq_of_mul_eq_one_right (prefixRevPerm_mul_self k hk)

theorem prefixRevSigns_prefixRevFun (k : ℕ) (hk : k ≤ n) (i : Fin n) :
    prefixRevSigns n k (prefixRevFun n k hk i) = prefixRevSigns n k i := by
  have h := prefixRevFun_val n k hk i
  unfold prefixRevSigns
  by_cases hi : i.val < k
  · rw [ite_eq_left hi, ite_eq_left (by rw [h, ite_eq_left hi]; omega)]
  · rw [ite_eq_right hi, ite_eq_right (by rw [h, ite_eq_right hi]; exact hi)]

theorem multiplicativeZModTwo_mul_self (x : Multiplicative (ZMod 2)) : x * x = 1 := by
  revert x; decide

theorem multiplicativeZModTwo_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  revert x; decide

theorem multiplicativeZModTwo_ofAdd_one_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
  decide

theorem mulAutArrow_prefixRevPerm (k : ℕ) (hk : k ≤ n)
    (f : Fin n → Multiplicative (ZMod 2)) (i : Fin n) :
    mulAutArrow (prefixRevPerm n k hk) f i = f (prefixRevFun n k hk i) := by
  rw [mulAutArrow_apply_apply]
  change f ((prefixRevPerm n k hk)⁻¹ i) = _
  rw [prefixRevPerm_inv]
  rfl

theorem signedPrefixReversal_mul_self (k : ℕ) (hk : k ≤ n) :
    signedPrefixReversal n k hk * signedPrefixReversal n k hk = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · funext i
    change prefixRevSigns n k i * mulAutArrow (prefixRevPerm n k hk) (prefixRevSigns n k) i = 1
    rw [mulAutArrow_prefixRevPerm, prefixRevSigns_prefixRevFun, multiplicativeZModTwo_mul_self]
  · exact prefixRevPerm_mul_self k hk

theorem signedPrefixReversal_inv (k : ℕ) (hk : k ≤ n) :
    (signedPrefixReversal n k hk)⁻¹ = signedPrefixReversal n k hk :=
  inv_eq_of_mul_eq_one_right (signedPrefixReversal_mul_self k hk)

-- Conjugating a pure sign change by a signed prefix reversal moves its signs along the
-- prefix reversal.
theorem signedPrefixReversal_conj_inl (k : ℕ) (hk : k ≤ n)
    (f : Fin n → Multiplicative (ZMod 2)) :
    signedPrefixReversal n k hk * SemidirectProduct.inl f * signedPrefixReversal n k hk =
      SemidirectProduct.inl (fun i => f (prefixRevFun n k hk i)) := by
  refine SemidirectProduct.ext ?_ ?_
  · funext i
    change prefixRevSigns n k i * mulAutArrow (prefixRevPerm n k hk) f i *
        mulAutArrow (prefixRevPerm n k hk * 1) (prefixRevSigns n k) i = f (prefixRevFun n k hk i)
    rw [mul_one, mulAutArrow_prefixRevPerm, mulAutArrow_prefixRevPerm,
      prefixRevSigns_prefixRevFun, mul_comm (prefixRevSigns n k i), mul_assoc,
      multiplicativeZModTwo_mul_self, mul_one]
  · change prefixRevPerm n k hk * 1 * prefixRevPerm n k hk = 1
    rw [mul_one, prefixRevPerm_mul_self]

theorem signedPrefixReversal_mem_closure_burntPancakeGens (j : Fin n) :
    signedPrefixReversal n (j.val + 1) (Nat.succ_le_of_lt j.isLt) ∈
      Subgroup.closure (burntPancakeGens n : Set (SignedPermGroup n)) :=
  Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

theorem signedPrefixReversal_one (h : 1 ≤ n) (h0 : 0 < n) :
    signedPrefixReversal n 1 h =
      SemidirectProduct.inl (Pi.mulSingle (⟨0, h0⟩ : Fin n) (Multiplicative.ofAdd (1 : ZMod 2)) :
        Fin n → Multiplicative (ZMod 2)) := by
  refine SemidirectProduct.ext ?_ ?_
  · funext i
    change prefixRevSigns n 1 i = (Pi.mulSingle (⟨0, h0⟩ : Fin n)
      (Multiplicative.ofAdd (1 : ZMod 2)) : Fin n → Multiplicative (ZMod 2)) i
    unfold prefixRevSigns
    by_cases hi : i.val < 1
    · have hi0 : i = ⟨0, h0⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
      rw [ite_eq_left hi, hi0, Pi.mulSingle_eq_same]
    · have hi0 : i ≠ ⟨0, h0⟩ := fun h => hi (by rw [h]; exact Nat.zero_lt_one)
      rw [ite_eq_right hi, Pi.mulSingle_eq_of_ne hi0]
  · change prefixRevPerm n 1 h = 1
    exact Equiv.ext fun i => Fin.ext (by
      rw [prefixRevPerm_apply, prefixRevFun_val, Equiv.Perm.one_apply]
      split <;> omega)

theorem inl_mulSingle_mem_closure_burntPancakeGens (j : Fin n) :
    SemidirectProduct.inl (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod 2)) :
        Fin n → Multiplicative (ZMod 2)) ∈
      Subgroup.closure (burntPancakeGens n : Set (SignedPermGroup n)) := by
  have h0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have h1 := signedPrefixReversal_mem_closure_burntPancakeGens (n := n) ⟨0, h0⟩
  have hj := signedPrefixReversal_mem_closure_burntPancakeGens j
  change signedPrefixReversal n 1 (Nat.succ_le_of_lt h0) ∈ _ at h1
  rw [signedPrefixReversal_one _ h0] at h1
  have hconj := Subgroup.mul_mem _ (Subgroup.mul_mem _ hj h1) hj
  rw [signedPrefixReversal_conj_inl] at hconj
  have key : ∀ i : Fin n,
      prefixRevFun n (j.val + 1) (Nat.succ_le_of_lt j.isLt) i = ⟨0, h0⟩ ↔ i = j := by
    intro i
    have hz : ((⟨0, h0⟩ : Fin n) : ℕ) = 0 := rfl
    rw [Fin.ext_iff, Fin.ext_iff, prefixRevFun_val]
    split <;> omega
  have heq : (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod 2)) :
      Fin n → Multiplicative (ZMod 2)) = fun i =>
      (Pi.mulSingle (⟨0, h0⟩ : Fin n) (Multiplicative.ofAdd (1 : ZMod 2)) :
        Fin n → Multiplicative (ZMod 2))
        (prefixRevFun n (j.val + 1) (Nat.succ_le_of_lt j.isLt) i) := by
    funext i
    by_cases hij : i = j
    · rw [Pi.mulSingle_apply, ite_eq_left hij, Pi.mulSingle_apply, ite_eq_left ((key i).2 hij)]
    · rw [Pi.mulSingle_apply, ite_eq_right hij, Pi.mulSingle_apply, ite_eq_right (mt (key i).1 hij)]
  rw [heq]
  exact hconj

theorem inl_mem_closure_burntPancakeGens (f : Fin n → Multiplicative (ZMod 2)) :
    SemidirectProduct.inl f ∈ Subgroup.closure (burntPancakeGens n : Set (SignedPermGroup n)) := by
  have hf : f ∈ (Subgroup.closure (burntPancakeGens n : Set (SignedPermGroup n))).comap
      SemidirectProduct.inl := by
    rw [← Finset.univ_prod_mulSingle f]
    refine Subgroup.prod_mem _ fun j _ => ?_
    rcases multiplicativeZModTwo_cases (f j) with h | h
    · rw [h, Pi.mulSingle_one]
      exact Subgroup.one_mem _
    · rw [h]
      exact inl_mulSingle_mem_closure_burntPancakeGens j
  exact hf

theorem inr_prefixRevPerm_mem_closure_burntPancakeGens (k : ℕ) (hk : k ≤ n) (hk1 : 1 ≤ k) :
    SemidirectProduct.inr (prefixRevPerm n k hk) ∈
      Subgroup.closure (burntPancakeGens n : Set (SignedPermGroup n)) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
  have h := signedPrefixReversal_mem_closure_burntPancakeGens (n := n) ⟨j, by omega⟩
  have hl := inl_mem_closure_burntPancakeGens (prefixRevSigns n (j + 1))
  have hprod := Subgroup.mul_mem _ (Subgroup.inv_mem _ hl) h
  change (SemidirectProduct.inl (prefixRevSigns n (j + 1)))⁻¹ *
      (⟨prefixRevSigns n (j + 1), prefixRevPerm n (j + 1) hk⟩ : SignedPermGroup n) ∈ _ at hprod
  rwa [SemidirectProduct.mk_eq_inl_mul_inr, ← mul_assoc, inv_mul_cancel, one_mul] at hprod

-- An adjacent transposition is the conjugate of the second prefix reversal by a prefix
-- reversal.
theorem inr_swap_mem_closure_burntPancakeGens (a b : Fin n) (hab : b.val = a.val + 1) :
    SemidirectProduct.inr (Equiv.swap a b) ∈
      Subgroup.closure (burntPancakeGens n : Set (SignedPermGroup n)) := by
  have hb := b.isLt
  have hk : a.val + 2 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have hswap : Equiv.swap a b = prefixRevPerm n (a.val + 2) hk * prefixRevPerm n 2 h2 *
      (prefixRevPerm n (a.val + 2) hk)⁻¹ := by
    rw [prefixRevPerm_inv]
    refine Equiv.ext fun i => Fin.ext ?_
    simp only [Equiv.Perm.mul_apply, prefixRevPerm_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2' <;>
      simp only [Fin.ext_iff, prefixRevFun_val] at * <;> split_ifs at * <;> omega
  rw [hswap, map_mul, map_mul, map_inv]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (inr_prefixRevPerm_mem_closure_burntPancakeGens _ hk (by omega))
    (inr_prefixRevPerm_mem_closure_burntPancakeGens _ h2 (by omega)))
    (Subgroup.inv_mem _ (inr_prefixRevPerm_mem_closure_burntPancakeGens _ hk (by omega)))

theorem inr_mem_closure_burntPancakeGens (σ : Equiv.Perm (Fin n)) :
    SemidirectProduct.inr σ ∈ Subgroup.closure (burntPancakeGens n : Set (SignedPermGroup n)) := by
  cases n with
  | zero =>
    rw [show σ = 1 from Equiv.ext fun i => i.elim0, map_one]
    exact Subgroup.one_mem _
  | succ m =>
    have hle : Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) ≤
        (Subgroup.closure
          (burntPancakeGens (m + 1) : Set (SignedPermGroup (m + 1)))).toSubmonoid.comap
            SemidirectProduct.inr := by
      rw [Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      exact inr_swap_mem_closure_burntPancakeGens _ _ (by simp)
    exact hle (by rw [Equiv.Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top σ)

theorem mem_closure_burntPancakeGens (g : SignedPermGroup n) :
    g ∈ Subgroup.closure (burntPancakeGens n : Set (SignedPermGroup n)) := by
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  exact Subgroup.mul_mem _ (inl_mem_closure_burntPancakeGens _) (inr_mem_closure_burntPancakeGens _)

theorem inv_mem_burntPancakeGens {s : SignedPermGroup n} (hs : s ∈ burntPancakeGens n) :
    s⁻¹ ∈ burntPancakeGens n := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
  rw [signedPrefixReversal_inv]
  exact hs

theorem one_notMem_burntPancakeGens : (1 : SignedPermGroup n) ∉ burntPancakeGens n := by
  intro h
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
  have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have h0 : prefixRevSigns n (j.val + 1) ⟨0, hpos⟩ = (1 : SignedPermGroup n).left ⟨0, hpos⟩ :=
    congrArg (fun x : SignedPermGroup n => x.left ⟨0, hpos⟩) hj
  unfold prefixRevSigns at h0
  rw [ite_eq_left (Nat.succ_pos _)] at h0
  exact multiplicativeZModTwo_ofAdd_one_ne_one h0

theorem signedPrefixReversal_injective :
    Function.Injective
      (fun j : Fin n => signedPrefixReversal n (j.val + 1) (Nat.succ_le_of_lt j.isLt)) := by
  intro a b hab
  have key : ∀ a b : Fin n, a.val < b.val →
      signedPrefixReversal n (a.val + 1) (Nat.succ_le_of_lt a.isLt) ≠
        signedPrefixReversal n (b.val + 1) (Nat.succ_le_of_lt b.isLt) := by
    intro a b hlt h
    have hb := congrArg (fun x : SignedPermGroup n => x.left b) h
    change prefixRevSigns n (a.val + 1) b = prefixRevSigns n (b.val + 1) b at hb
    unfold prefixRevSigns at hb
    rw [ite_eq_right (by omega), ite_eq_left (Nat.lt_succ_self _)] at hb
    exact multiplicativeZModTwo_ofAdd_one_ne_one hb.symm
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact key a b h hab
  · exact key b a h hab.symm

theorem card_burntPancakeGens : (burntPancakeGens n).card = n := by
  rw [burntPancakeGens, Finset.card_image_of_injective _ signedPrefixReversal_injective,
    Finset.card_univ, Fintype.card_fin]

theorem exists_list_prod_eq_of_burntPancakeGens (g : SignedPermGroup n) :
    ∃ l : List (SignedPermGroup n), (∀ s ∈ l, s ∈ burntPancakeGens n) ∧ l.prod = g := by
  have hg : g ∈ (Subgroup.closure (burntPancakeGens n : Set (SignedPermGroup n))).toSubmonoid :=
    mem_closure_burntPancakeGens g
  rw [Subgroup.closure_toSubmonoid] at hg
  obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hg
  refine ⟨l, fun s hs => ?_, hprod⟩
  rcases hl s hs with h | h
  · exact h
  · rw [← inv_inv s]
    exact inv_mem_burntPancakeGens h

end Generation

set_option linter.unusedVariables false in
/-- **Burnt pancake graph and burnt pancake number.** For $n \ge 1$, the *burnt pancake graph*
$BP_n = \mathrm{Cay}(B_n, S_{\mathrm{bp}})$ is the $n$-regular undirected Cayley graph of the
hyperoctahedral group $B_n = (\mathbb{Z}/2\mathbb{Z}) \wr S_n$ of signed permutations,
generated by the $n$ signed prefix reversals
$S_{\mathrm{bp}} = \{\bar{r}_1, \dots, \bar{r}_n\}$, where $\bar{r}_k$ is the signed permutation
that reverses the first $k$ entries and negates all $k$ of their signs:
$(a_1, \dots, a_n) \cdot \bar{r}_k = (-a_k, \dots, -a_1, a_{k+1}, \dots, a_n)$.
The *$n$-th burnt pancake number* is the diameter $g(n) = \mathrm{diam}(BP_n)$.

Sources: W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*,
Discrete Math. 27(1) (1979), 47–57, Section 3,
https://doi.org/10.1016/0012-365x%2879%2990068-2;
D. S. Cohen and M. Blum, *On the problem of sorting burnt pancakes*,
Discrete Appl. Math. 61(2) (1995), 105–120, Section 1,
https://doi.org/10.1016/0166-218x%2894%2900009-3. -/
@[nolint unusedArguments]
public noncomputable def burntPancakeGraph (n : ℕ) (hn : 1 ≤ n) :
  { p : RegularCayleyGraph (SignedPermGroup n) n × ℕ //
    p.1.gen = burntPancakeGens n ∧ p.2 = cayleyDiameter p.1 } :=
  let Γ : RegularCayleyGraph (SignedPermGroup n) n :=
    { gen := burntPancakeGens n
      symm_mem := fun _ hs => inv_mem_burntPancakeGens hs
      one_not_mem := one_notMem_burntPancakeGens
      connected := exists_list_prod_eq_of_burntPancakeGens
      regular := card_burntPancakeGens }
  ⟨(Γ, cayleyDiameter Γ), rfl, rfl⟩

/-! ### Checks on small cases -/

-- The second signed prefix reversal of `B_3` negates the signs of the first two positions and
-- swaps those positions.
example : (signedPrefixReversal 3 2 (by omega)).left =
      ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, 1] ∧
    ∀ i, (signedPrefixReversal 3 2 (by omega)).right i = Equiv.swap 0 1 i := by
  decide +kernel

-- Reading a signed permutation `⟨f, σ⟩` as the sequence whose `i`-th entry is `σ i + 1` with sign
-- `f (σ i)`, right multiplication by the second signed prefix reversal turns `(3, -2, 1)` into
-- `(2, -3, 1)`, as in the displayed formula, and these two vertices are adjacent.
example :
    let x : SignedPermGroup 3 := ⟨![1, Multiplicative.ofAdd 1, 1], Equiv.swap 0 2⟩
    let entries := fun (y : SignedPermGroup 3) (i : Fin 3) =>
      (if y.left (y.right i) = 1 then (1 : ℤ) else -1) * ((y.right i : ℕ) + 1 : ℤ)
    entries x = ![3, -2, 1] ∧
      entries (x * signedPrefixReversal 3 2 (by omega)) = ![2, -3, 1] ∧
      x⁻¹ * (x * signedPrefixReversal 3 2 (by omega)) ∈
        (burntPancakeGraph 3 (by omega)).1.1.gen := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [(burntPancakeGraph 3 (by omega)).2.1, inv_mul_cancel_left]
  exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩

-- Every signed prefix reversal of `B_3` is an involution, so adjacency is symmetric.
example : ∀ j : Fin 3,
    (signedPrefixReversal 3 (j.val + 1) (Nat.succ_le_of_lt j.isLt) *
        signedPrefixReversal 3 (j.val + 1) (Nat.succ_le_of_lt j.isLt)).left = 1 ∧
      ∀ i, (signedPrefixReversal 3 (j.val + 1) (Nat.succ_le_of_lt j.isLt) *
        signedPrefixReversal 3 (j.val + 1) (Nat.succ_le_of_lt j.isLt)).right i = i := by
  decide +kernel

-- The identity and the transposition of the last two positions of `B_3` are not adjacent.
example : (⟨1, Equiv.swap 1 2⟩ : SignedPermGroup 3) ∉ burntPancakeGens 3 := by
  rw [burntPancakeGens, Finset.mem_image]
  rintro ⟨j, -, hj⟩
  have hl := congrArg SemidirectProduct.left hj
  clear hj
  revert j
  decide +kernel

example : (burntPancakeGraph 4 (by omega)).1.1.gen.card = 4 :=
  (burntPancakeGraph 4 (by omega)).1.1.regular

end WantedExt.GroupTheory.BurntPancakeGraphWanted
