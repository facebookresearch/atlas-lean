/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
public import CSLibExt.Computability.Complexity.FramedCNF.Normalize
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

-- Internal multi-tape Turing machine simulator, configuration view, input parser, and
-- polynomial evaluator for the #P threshold-language PSPACE construction.

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Internal

noncomputable section

open Turing Computability
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Recursive
open Cslib.Complexity.FramedCNF

-- Section 1: Encoding, binary arithmetic, and witness counting

private theorem bitDecode_listBool_eq_some_iff (block x : List Bool) :
    bitDecode (α := List Bool) block = some x ↔ block = bitEncode x := by
  constructor
  · intro h
    change (undelimitBlocks block).bind (·.mapM bitDecode) = some x at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨bs, hbs, hmap⟩ := h
    have hblocks : ∀ (fuel : ℕ) (s : List Bool) (cs : List (List Bool)),
        undelimitBlocksAux fuel s = some cs → s = (cs.map delimit).flatten := by
      intro fuel
      induction fuel with
      | zero =>
        intro s cs hcs
        cases s with
        | nil =>
          simp only [undelimitBlocksAux, Option.some.injEq] at hcs
          subst hcs; rfl
        | cons _ _ => simp [undelimitBlocksAux] at hcs
      | succ fuel ih =>
        intro s cs hcs
        cases s with
        | nil =>
          simp only [undelimitBlocksAux, Option.some.injEq] at hcs
          subst hcs; rfl
        | cons b t =>
          simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcs
          obtain ⟨⟨p₁, p₂⟩, hp, restCs, hrest, rfl⟩ := hcs
          rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hp, ih p₂ restCs hrest]
          simp
    have hmap_eq : ∀ (cs : List (List Bool)) (ys : List Bool),
        cs.mapM (bitDecode (α := Bool)) = some ys → cs = ys.map (bitEncode (α := Bool)) := by
      intro cs
      induction cs with
      | nil =>
        intro ys hys
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hys
        subst hys; rfl
      | cons c cs ih =>
        intro ys hys
        rw [List.mapM_cons] at hys
        cases hb : bitDecode (α := Bool) c with
        | none => simp [hb] at hys
        | some b =>
          rw [hb] at hys
          change (cs.mapM (bitDecode (α := Bool))).bind (fun t => some (b :: t)) = some ys at hys
          rw [Option.bind_eq_some_iff] at hys
          obtain ⟨ys', hys', hEq⟩ := hys
          obtain rfl := Option.some.inj hEq
          have hc : c = [b] := by
            cases c with
            | nil => simp [bitDecode, BitstringEncoding.toEncoding] at hb
            | cons b₀ t₀ =>
              cases t₀ with
              | nil =>
                simp only [bitDecode, BitstringEncoding.toEncoding, Option.some.injEq] at hb
                subst hb; rfl
              | cons _ _ => simp [bitDecode, BitstringEncoding.toEncoding] at hb
          rw [hc, ih ys' hys']
          rfl
    have h1 := hblocks block.length block bs hbs
    have h2 := hmap_eq bs x hmap
    rw [h1, h2]
    rfl
  · rintro rfl
    exact bitDecode_bitEncode x

theorem bitDecode_pair_listBool_nat_iff (y : List Bool) (x : List Bool) (k : ℕ) :
    bitDecode (α := List Bool × ℕ) y = some (x, k) ↔
      ∃ rest, y = delimit (bitEncode x) ++ rest ∧ k = decodeNat rest := by
  have hunfold : ∀ s : List Bool, bitDecode (α := List Bool × ℕ) s =
      match undelimit s with
      | none => none
      | some (block, rest) =>
        match bitDecode (α := List Bool) block, bitDecode (α := ℕ) rest with
        | some a, some b => some (a, b)
        | _, _ => none := by
    intro s
    cases hu : undelimit s with
    | none => simp [bitDecode, BitstringEncoding.toEncoding, hu]
    | some p =>
      rcases p with ⟨block, rest⟩
      simp only [bitDecode, BitstringEncoding.toEncoding, hu]
      cases (undelimitBlocks block).bind (List.mapM (bitDecode (α := Bool))) <;>
        cases encodingNatBool.decode rest <;> rfl
  rw [hunfold]
  constructor
  · intro h
    cases hu : undelimit y with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨block, rest⟩
      simp only [hu] at h
      have hnat : bitDecode (α := ℕ) rest = some (decodeNat rest) := rfl
      rw [hnat] at h
      cases hb : bitDecode (α := List Bool) block with
      | none => simp [hb] at h
      | some a =>
        simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rest, ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu).trans
          (by rw [(bitDecode_listBool_eq_some_iff block a).mp hb]), rfl⟩
  · rintro ⟨rest, rfl, rfl⟩
    rw [undelimit_delimit]
    simp only [bitDecode_bitEncode]
    rfl

def xBitEnc (b : Bool) : List Bool := [true, true, true, b, true, false]

theorem delimit_bitEncode_listBool (x : List Bool) :
    delimit (bitEncode x) = (x.map xBitEnc).flatten ++ [false] := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change delimit ([true, b, false] ++ bitEncode t) =
      xBitEnc b ++ ((t.map xBitEnc).flatten ++ [false])
    rw [← ih]
    rfl

theorem bitsVal_headD_tail (l : List Bool) :
    bitsVal l = (l.headD false).toNat + 2 * bitsVal l.tail := by
  cases l with
  | nil => rfl
  | cons b t => cases b <;> simp [bitsVal]; omega

theorem bitsVal_normalizeNat (rest : List Bool) :
    bitsVal (normalizeNat rest) = decodeNat rest := by
  rw [normalizeNat_eq_encode_decode, bitsVal_encodeNat]

def natToBits (m n : ℕ) : List Bool :=
  List.ofFn fun i : Fin m => n.testBit i.val

theorem natToBits_length (m n : ℕ) : (natToBits m n).length = m := by
  simp [natToBits]

theorem natToBits_zero (m : ℕ) : natToBits m 0 = List.replicate m false := by
  apply List.ext_getElem (by simp [natToBits])
  intro i hi _
  simp [natToBits]

theorem natToBits_two_pow_sub_one (m : ℕ) :
    natToBits m (2 ^ m - 1) = List.replicate m true := by
  apply List.ext_getElem (by simp [natToBits])
  intro i hi _
  have him : i < m := by simpa [natToBits] using hi
  simp [natToBits, Nat.testBit_two_pow_sub_one]

private theorem bitsVal_natToBits (m n : ℕ) (hn : n < 2 ^ m) :
    bitsVal (natToBits m n) = n := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ m ih =>
    have hcons : natToBits (m + 1) n = n.testBit 0 :: natToBits m (n / 2) := by
      apply List.ext_getElem (by simp [natToBits])
      intro i hi _
      cases i with
      | zero => simp [natToBits]
      | succ j =>
        simp [natToBits, Nat.testBit_div_two]
    rw [hcons, bitsVal_headD_tail]
    change (n.testBit 0).toNat + 2 * bitsVal (natToBits m (n / 2)) = n
    rw [ih (n / 2) (by rw [pow_succ'] at hn; omega), Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

private theorem testBit_bitsVal_ofFn {m : ℕ} (w : Fin m → Bool) (i : Fin m) :
    (bitsVal (List.ofFn w)).testBit i.val = w i := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [List.ofFn_succ, bitsVal_headD_tail]
    change ((w 0).toNat + 2 * bitsVal (List.ofFn fun k : Fin m => w k.succ)).testBit i.val = w i
    rcases i with ⟨j, hj⟩
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases hw : w 0 <;> simp [hw]
    | succ j =>
      have hdiv : ((w 0).toNat + 2 * bitsVal (List.ofFn fun k : Fin m => w k.succ)) / 2 =
          bitsVal (List.ofFn fun k : Fin m => w k.succ) := by
        cases w 0 with
        | false => simp
        | true => simp; omega
      rw [Nat.testBit_succ, hdiv]
      exact ih (fun k => w k.succ) ⟨j, by omega⟩

private theorem bitsVal_ofFn_lt {m : ℕ} (w : Fin m → Bool) :
    bitsVal (List.ofFn w) < 2 ^ m := by
  induction m with
  | zero => simp [bitsVal]
  | succ m ih =>
    rw [List.ofFn_succ, bitsVal_headD_tail, pow_succ']
    change (w 0).toNat + 2 * bitsVal (List.ofFn fun k : Fin m => w k.succ) < 2 * 2 ^ m
    have := ih (fun k => w k.succ)
    cases w 0 <;> (simp; omega)

theorem ncard_witnesses_eq_filter_range (R : List Bool × List Bool → Bool) (x : List Bool)
    (m : ℕ) :
    Set.ncard {w : Fin m → Bool | R (x, List.ofFn w) = true} =
      ((Finset.range (2 ^ m)).filter fun n => R (x, natToBits m n) = true).card := by
  let e : Fin (2 ^ m) ≃ (Fin m → Bool) :=
    { toFun := fun n i => n.val.testBit i.val
      invFun := fun w => ⟨bitsVal (List.ofFn w), bitsVal_ofFn_lt w⟩
      left_inv := fun n => Fin.ext (bitsVal_natToBits m n.val n.isLt)
      right_inv := fun w => funext fun i => testBit_bitsVal_ofFn w i }
  rw [Set.ncard_eq_toFinset_card']
  have h1 : ({w : Fin m → Bool | R (x, List.ofFn w) = true}).toFinset =
      Finset.univ.filter (fun w : Fin m → Bool => R (x, List.ofFn w) = true) := by
    ext w; simp
  rw [h1]
  refine Finset.card_bij (fun w _ => (e.symm w).val) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hw ⊢
    refine ⟨(e.symm w).isLt, ?_⟩
    have hof : natToBits m (e.symm w).val = List.ofFn w := by
      unfold natToBits
      congr 1
      funext i
      exact testBit_bitsVal_ofFn w i
    rw [hof]
    exact hw
  · intro w₁ _ w₂ _ h
    exact e.symm.injective (Fin.ext h)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨e ⟨n, hn.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hn.2
    · simp

theorem natToBits_succ_split {m n : ℕ} (hn : n + 1 < 2 ^ m) :
    ∃ k < m,
      natToBits m n = List.replicate k true ++ false :: (natToBits m n).drop (k + 1) ∧
      natToBits m (n + 1) = List.replicate k false ++ true :: (natToBits m n).drop (k + 1) := by
  have hex : ∃ i < m, n.testBit i = false := by
    by_contra h
    push Not at h
    have hall : ∀ i < m, n.testBit i = true := fun i hi => Bool.eq_true_of_not_eq_false (h i hi)
    have hbits : natToBits m n = List.replicate m true := by
      apply List.ext_getElem (by simp [natToBits])
      intro i hi _
      have him : i < m := by simpa [natToBits] using hi
      simp [natToBits, hall i him]
    have hval : bitsVal (natToBits m n) = n := bitsVal_natToBits m n (by omega)
    have hmax : bitsVal (natToBits m (2 ^ m - 1)) = 2 ^ m - 1 :=
      bitsVal_natToBits m (2 ^ m - 1) (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos)
    rw [natToBits_two_pow_sub_one] at hmax
    rw [hbits, hmax] at hval
    omega
  classical
  let k := Nat.find hex
  have hk_spec : k < m ∧ n.testBit k = false := Nat.find_spec hex
  have hk_min : ∀ i < k, n.testBit i = true := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact Bool.eq_true_of_not_eq_false (this (hi.trans hk_spec.1))
  refine ⟨k, hk_spec.1, ?_, ?_⟩
  · apply List.ext_getElem (by simp [natToBits]; omega)
    intro i hi _
    have him : i < m := by simpa [natToBits] using hi
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      simp [natToBits, hk_min i hlt]
    · simp [List.getElem_append_right, natToBits, hk_spec.2]
    · have hge : (List.replicate k true).length ≤ i := by simp; omega
      rw [List.getElem_append_right hge]
      have hidx : i - (List.replicate k true).length = (i - (k + 1)) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_drop, natToBits, List.getElem_ofFn,
        show k + 1 + (i - (k + 1)) = i by omega]
  · have hmod : n % 2 ^ k = 2 ^ k - 1 := by
      have heq : natToBits k (n % 2 ^ k) = natToBits k (2 ^ k - 1) := by
        apply List.ext_getElem (by simp [natToBits])
        intro i hi _
        have hik : i < k := by simpa [natToBits] using hi
        simp [natToBits, Nat.testBit_mod_two_pow, hk_min i hik, Nat.testBit_two_pow_sub_one]
      have h1 := bitsVal_natToBits k (n % 2 ^ k) (Nat.mod_lt _ (Nat.two_pow_pos k))
      have h2 := bitsVal_natToBits k (2 ^ k - 1) (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
      rw [heq] at h1
      omega
    have hdiv_even : (n / 2 ^ k) % 2 = 0 := by
      have htb := hk_spec.2
      rw [Nat.testBit_eq_decide_div_mod_eq] at htb
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h
      · exact h
      · simp [h] at htb
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have hn_eq : n = 2 ^ k * (n / 2 ^ k) + (2 ^ k - 1) := by
      have := Nat.div_add_mod n (2 ^ k)
      omega
    have hn1_eq : n + 1 = 2 ^ k * (n / 2 ^ k + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    apply List.ext_getElem (by simp [natToBits]; omega)
    intro i hi _
    have him : i < m := by simpa [natToBits] using hi
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
      simp only [natToBits, List.getElem_ofFn, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv2 : (n + 1) / 2 ^ i = 2 ^ (k - i) * (n / 2 ^ k + 1) := by
        rw [hn1_eq]
        have hk_i : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hk_i, mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos i)]
      rw [hdiv2]
      have hev : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
      have hmod0 : 2 ^ (k - i) * (n / 2 ^ k + 1) % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hev _)
      simp [hmod0]
    · simp only [List.getElem_append_right (show (List.replicate k false).length ≤ k by simp),
        List.length_replicate, Nat.sub_self, List.getElem_cons_zero, natToBits, List.getElem_ofFn,
        Nat.testBit_eq_decide_div_mod_eq]
      have hdivk : (n + 1) / 2 ^ k = n / 2 ^ k + 1 := by
        rw [hn1_eq, Nat.mul_div_right _ hpow]
      rw [hdivk]
      have : (n / 2 ^ k + 1) % 2 = 1 := by omega
      simp [this]
    · have hge : (List.replicate k false).length ≤ i := by simp; omega
      rw [List.getElem_append_right hge]
      have hidx : i - (List.replicate k false).length = (i - (k + 1)) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_drop, natToBits, List.getElem_ofFn,
        show k + 1 + (i - (k + 1)) = i by omega, Nat.testBit_eq_decide_div_mod_eq]
      have hdi : (n + 1) / 2 ^ i = n / 2 ^ i := by
        have hi_split : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, Nat.add_sub_of_le hgt.le]
        rw [hi_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hn1_eq,
          Nat.mul_div_right _ hpow]
        have h2 : 2 ^ (i - k) = 2 * 2 ^ (i - k - 1) := by
          conv_lhs => rw [show i - k = (i - k - 1) + 1 by omega, pow_succ']
        rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      rw [hdi]

-- Section 2: Finite reachable symbols and statements of a `FinTM2`

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

noncomputable abbrev Sym (T : FinTM2) (k : T.K) :=
  {x : T.Γ k // x ∈ (relevant_finite T k).toFinset}

theorem mem_relevant_finset_iff (T : FinTM2) (k : T.K) (x : T.Γ k) :
    x ∈ (relevant_finite T k).toFinset ↔ x ∈ relevant T k :=
  Set.Finite.mem_toFinset _

noncomputable def allStmts (T : FinTM2) : Finset (TM2.Stmt T.Γ T.Λ T.σ) := by
  classical exact Finset.univ.biUnion fun l => TM2.stmts₁ (T.m l)

noncomputable abbrev StmtId (T : FinTM2) :=
  {q : TM2.Stmt T.Γ T.Λ T.σ // q ∈ allStmts T}

theorem mem_allStmts_m (T : FinTM2) (l : T.Λ) : T.m l ∈ allStmts T := by
  classical
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, TM2.stmts₁_self⟩

theorem mem_allStmts_of_mem_stmts₁ {T : FinTM2} {q₁ q₂ : TM2.Stmt T.Γ T.Λ T.σ}
    (hq₂ : q₂ ∈ allStmts T) (h : q₁ ∈ TM2.stmts₁ q₂) : q₁ ∈ allStmts T := by
  classical
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hq₂
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, TM2.stmts₁_trans hl h⟩

private theorem pushes_subset_of_mem_stmts₁ {T : FinTM2} {k : T.K}
    {q₁ q₂ : TM2.Stmt T.Γ T.Λ T.σ} (h : q₁ ∈ TM2.stmts₁ q₂) :
    pushes T k q₁ ⊆ pushes T k q₂ := by
  classical
  induction q₂ with
  | push k' f q ih =>
    simp only [TM2.stmts₁, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact subset_rfl
    · exact (ih h).trans Set.subset_union_right
  | peek _ _ q ih | pop _ _ q ih | load _ q ih =>
    simp only [TM2.stmts₁, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact subset_rfl
    · exact ih h
  | branch _ q₁' q₂' ih₁ ih₂ =>
    simp only [TM2.stmts₁, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact subset_rfl
    · exact (ih₁ h).trans Set.subset_union_left
    · exact (ih₂ h).trans Set.subset_union_right
  | goto _ =>
    simp only [TM2.stmts₁, Finset.mem_singleton] at h
    subst h; exact subset_rfl
  | halt =>
    simp only [TM2.stmts₁, Finset.mem_singleton] at h
    subst h; exact subset_rfl

theorem push_mem_relevant_of_mem_allStmts {T : FinTM2} {k : T.K}
    {f : T.σ → T.Γ k} {q' : TM2.Stmt T.Γ T.Λ T.σ}
    (hq : TM2.Stmt.push k f q' ∈ allStmts T) (v : T.σ) :
    f v ∈ (relevant_finite T k).toFinset := by
  classical
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hq
  rw [mem_relevant_finset_iff]
  have hsub := pushes_subset_of_mem_stmts₁ (T := T) (k := k) hl
  have hmem : f v ∈ pushes T k (.push k f q') := Set.mem_union_left _ (by simp)
  exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨l, hsub hmem⟩)

def pushCount {T : FinTM2} : TM2.Stmt T.Γ T.Λ T.σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

noncomputable def maxPush (T : FinTM2) : ℕ :=
  Finset.univ.sup fun l : T.Λ => pushCount (T.m l)

theorem pushCount_m_le (T : FinTM2) (l : T.Λ) : pushCount (T.m l) ≤ maxPush T :=
  Finset.le_sup (f := fun l : T.Λ => pushCount (T.m l)) (Finset.mem_univ l)

-- Section 3: Multi-tape simulator layout, states, and transitions

def polyDegrees (p : Polynomial ℕ) : List (Fin (p.natDegree + 1)) :=
  (List.finRange (p.natDegree + 1)).flatMap fun d => List.replicate (p.coeff d.val) d

private theorem sum_pow_polyDegrees (p : Polynomial ℕ) (n : ℕ) :
    ((polyDegrees p).map fun d => n ^ d.val).sum = p.eval n := by
  have hfm : ∀ (l : List (Fin (p.natDegree + 1))) (f : Fin (p.natDegree + 1) → List ℕ),
      (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
  unfold polyDegrees
  rw [List.map_flatMap, hfm]
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [← Fin.sum_univ_def, Polynomial.eval_eq_sum_range, Finset.sum_range]

abbrev TapeId (T : FinTM2) (D : ℕ) :=
  Fin 4 ⊕ Fin D ⊕ (k : T.K) × Sym T k

abbrev tX {T : FinTM2} {D : ℕ} : TapeId T D := .inl 0
abbrev tK {T : FinTM2} {D : ℕ} : TapeId T D := .inl 1
abbrev tW {T : FinTM2} {D : ℕ} : TapeId T D := .inl 2
abbrev tCnt {T : FinTM2} {D : ℕ} : TapeId T D := .inl 3
abbrev tCtr {T : FinTM2} {D : ℕ} (j : Fin D) : TapeId T D := .inr (.inl j)
abbrev tStk {T : FinTM2} {D : ℕ} (k : T.K) (a : Sym T k) : TapeId T D :=
  .inr (.inr ⟨k, a⟩)

abbrev ntapes (T : FinTM2) (D : ℕ) : ℕ :=
  Fintype.card (TapeId T D)

def tIdx (T : FinTM2) (D : ℕ) : TapeId T D ≃ Fin (ntapes T D) :=
  Fintype.equivFin (TapeId T D)

def listTape (l : List Bool) (z : ℤ) : Option Bool :=
  match z with
  | .ofNat n => l[n]?
  | .negSucc _ => none

def stkTape {T : FinTM2} {k : T.K} (s : List (Sym T k)) (a : Sym T k) (z : ℤ) :
    Option Bool := by
  classical
  exact match z with
  | .ofNat n => if s.reverse[n]? = some a then some true else none
  | .negSucc _ => none

def readSym {T : FinTM2} (k : T.K) (r : Sym T k → Option Bool) :
    Option (Sym T k) := by
  classical exact if h : ∃ a, r a = some true then some h.choose else none

theorem readSym_stkTape_empty {T : FinTM2} (k : T.K) :
    readSym k (fun a => stkTape ([] : List (Sym T k)) a (-1)) = none := by
  classical
  unfold readSym
  have h : ¬ ∃ a : Sym T k, stkTape ([] : List (Sym T k)) a (-1) = some true := by
    rintro ⟨a, ha⟩
    change none = some true at ha
    cases ha
  rw [dite_eq_right h]

theorem readSym_stkTape_cons {T : FinTM2} {k : T.K} (b : Sym T k)
    (rest : List (Sym T k)) :
    readSym k (fun a => stkTape (b :: rest) a (rest.length : ℤ)) = some b := by
  classical
  have hval : ∀ a : Sym T k, stkTape (b :: rest) a (rest.length : ℤ) =
      if b = a then some true else none := by
    intro a
    unfold stkTape
    simp only [List.reverse_cons, List.getElem?_append_right
      (show rest.reverse.length ≤ rest.length by simp), List.length_reverse, Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq]
  have hex : ∃ a, stkTape (b :: rest) a (rest.length : ℤ) = some true :=
    ⟨b, by rw [hval]; simp⟩
  unfold readSym
  rw [dite_eq_left hex]
  congr 1
  have hc := hex.choose_spec
  rw [hval] at hc
  split_ifs at hc with heq
  exact heq.symm

inductive Control (T : FinTM2) (p : Polynomial ℕ)
  | parse0 | parse1 | parse2 | parse3 | parse4 | parse5
  | copyK (lastFalse : Bool)
  | rewindK
  | rewindX
  | evalTerm (i : Fin ((polyDegrees p).length + 1))
  | evalCheck (i : Fin (polyDegrees p).length) (j : Fin p.natDegree)
  | evalRewind (i : Fin (polyDegrees p).length) (j : Fin p.natDegree)
  | rewindWInit
  | loadWSeek | loadW0 | loadW1 (b : Bool) | loadW2
  | loadXSeek | loadX0 | loadX1 (b : Bool) | loadX2 (b : Bool) | loadX3 | loadX4 | loadX5
  | sim (q : StmtId T) (v : T.σ) (moved : Bool)
  | readOut
  | incCount | rewindCount
  | incW | rewindW
  | cmp (le : Bool)
deriving Fintype

abbrev WriteMove := Option (Option Bool) × SignType

noncomputable def tapeFn {T : FinTM2} {D : ℕ} {α : Type*}
    (x k w cnt : α) (ctr : Fin D → α) (stk : ∀ k : T.K, Sym T k → α)
    (i : Fin (ntapes T D)) : α :=
  match (tIdx T D).symm i with
  | .inl 0 => x
  | .inl 1 => k
  | .inl 2 => w
  | .inl 3 => cnt
  | .inr (.inl j) => ctr j
  | .inr (.inr ⟨k', a⟩) => stk k' a

noncomputable def command {T : FinTM2} {p : Polynomial ℕ}
    (next : Option (Control T p)) (d : SignType := 0)
    (x : WriteMove := (none, 0)) (k : WriteMove := (none, 0))
    (w : WriteMove := (none, 0)) (cnt : WriteMove := (none, 0))
    (ctr : Fin p.natDegree → WriteMove := fun _ => (none, 0))
    (stk : ∀ k : T.K, Sym T k → WriteMove := fun _ _ => (none, 0))
    (out : Option Bool := none) :
    Action (ntapes T p.natDegree) Bool (Control T p) :=
  ⟨d, tapeFn x k w cnt ctr stk, out, next⟩

noncomputable def pushStk {T : FinTM2} (k₀ : T.K) (a : Sym T k₀) :
    ∀ k : T.K, Sym T k → WriteMove := fun k b => by
  classical
  exact if h : k = k₀ then
    if h ▸ b = a then (some (some true), 1) else (none, 1)
  else (none, 0)

def moveStk {T : FinTM2} (k₀ : T.K) (dir : SignType) :
    ∀ k : T.K, Sym T k → WriteMove := fun k _ =>
  if k = k₀ then (none, dir) else (none, 0)

def eraseStk {T : FinTM2} (k₀ : T.K) :
    ∀ k : T.K, Sym T k → WriteMove := fun k _ =>
  if k = k₀ then (some none, 0) else (none, 0)

noncomputable def inSym {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (b : Bool) : Sym M.tm M.tm.k₀ :=
  ⟨M.inputAlphabet.symm b, (mem_relevant_finset_iff M.tm M.tm.k₀ _).mpr (Set.mem_union_right _ rfl)⟩

noncomputable def transition {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    (s : Control M.tm p) (inp : Option Bool)
    (r : Fin (ntapes M.tm p.natDegree) → Option Bool) :
    Action (ntapes M.tm p.natDegree) Bool (Control M.tm p) :=
  let T := M.tm
  let D := p.natDegree
  let rX := r (tIdx T D tX)
  let rK := r (tIdx T D tK)
  let rW := r (tIdx T D tW)
  let rCnt := r (tIdx T D tCnt)
  let rCtr (j : Fin D) := r (tIdx T D (tCtr j))
  let rStk (k : T.K) (a : Sym T k) := r (tIdx T D (tStk k a))
  match s with
  | .parse0 =>
    match inp with
    | some false => command (some (.copyK false)) (d := 1)
    | some true => command (some .parse1) (d := 1)
    | none => command none (out := some false)
  | .parse1 =>
    match inp with
    | some true => command (some .parse2) (d := 1)
    | _ => command none (out := some false)
  | .parse2 =>
    match inp with
    | some true => command (some .parse3) (d := 1)
    | _ => command none (out := some false)
  | .parse3 =>
    match inp with
    | some b => command (some .parse4) (d := 1) (x := (some (some b), 1))
        (ctr := fun _ => (some (some true), 1))
    | none => command none (out := some false)
  | .parse4 =>
    match inp with
    | some true => command (some .parse5) (d := 1)
    | _ => command none (out := some false)
  | .parse5 =>
    match inp with
    | some false => command (some .parse0) (d := 1)
    | _ => command none (out := some false)
  | .copyK lastFalse =>
    match inp with
    | some b => command (some (.copyK (!b))) (d := 1) (k := (some (some b), 1))
    | none =>
      if lastFalse then
        command (some .rewindK) (k := (some (some true), 0))
      else
        command (some .rewindK) (k := (none, -1))
  | .rewindK =>
    match rK with
    | some _ => command (some .rewindK) (k := (none, -1))
    | none => command (some .rewindX) (k := (none, 1)) (x := (none, -1))
        (ctr := fun _ => (none, -1))
  | .rewindX =>
    match rX with
    | some _ => command (some .rewindX) (x := (none, -1)) (ctr := fun _ => (none, -1))
    | none => command (some (.evalTerm ⟨0, Nat.zero_lt_succ _⟩))
        (x := (none, 1)) (ctr := fun _ => (none, 1))
  | .evalTerm i =>
    if hi : i.val < (polyDegrees p).length then
      let deg := (polyDegrees p)[i.val]'hi
      if hd : deg.val = 0 then
        command (some (.evalTerm ⟨i.val + 1, by omega⟩)) (w := (some (some false), 1))
      else
        command (some (.evalCheck ⟨i.val, hi⟩ ⟨deg.val - 1, by have := deg.isLt; omega⟩))
    else
      command (some .rewindWInit) (w := (none, -1))
  | .evalCheck i j =>
    match rCtr j with
    | some _ =>
      if hj : j.val = 0 then
        command (some (.evalCheck i j)) (w := (some (some false), 1))
          (ctr := fun j' => if j' = j then (none, 1) else (none, 0))
      else
        command (some (.evalCheck i ⟨j.val - 1, by omega⟩))
    | none =>
      command (some (.evalRewind i j))
        (ctr := fun j' => if j' = j then (none, -1) else (none, 0))
  | .evalRewind i j =>
    match rCtr j with
    | some _ =>
      command (some (.evalRewind i j))
        (ctr := fun j' => if j' = j then (none, -1) else (none, 0))
    | none =>
      let deg := (polyDegrees p)[i.val]'i.isLt
      if hlt : j.val + 1 < deg.val then
        let jnext : Fin D := ⟨j.val + 1, by have := deg.isLt; omega⟩
        command (some (.evalCheck i jnext))
          (ctr := fun j' => if j' = j ∨ j' = jnext then (none, 1) else (none, 0))
      else
        command (some (.evalTerm ⟨i.val + 1, by have := i.isLt; omega⟩))
          (ctr := fun j' => if j' = j then (none, 1) else (none, 0))
  | .rewindWInit =>
    match rW with
    | some _ => command (some .rewindWInit) (w := (none, -1))
    | none => command (some .loadWSeek) (w := (none, 1))
  | .loadWSeek =>
    match rW with
    | some _ => command (some .loadWSeek) (w := (none, 1))
    | none => command (some .loadW0) (w := (none, -1))
  | .loadW0 =>
    match rW with
    | some b => command (some (.loadW1 b)) (stk := pushStk T.k₀ (inSym M false))
    | none => command (some .loadXSeek) (w := (none, 1)) (stk := pushStk T.k₀ (inSym M false))
  | .loadW1 b => command (some .loadW2) (stk := pushStk T.k₀ (inSym M b))
  | .loadW2 => command (some .loadW0) (w := (none, -1)) (stk := pushStk T.k₀ (inSym M true))
  | .loadXSeek =>
    match rX with
    | some _ => command (some .loadXSeek) (x := (none, 1))
    | none => command (some .loadX0) (x := (none, -1))
  | .loadX0 =>
    match rX with
    | some b => command (some (.loadX1 b)) (stk := pushStk T.k₀ (inSym M false))
    | none => command (some (.sim ⟨T.m T.main, mem_allStmts_m T T.main⟩ T.initialState false))
        (x := (none, 1))
  | .loadX1 b => command (some (.loadX2 b)) (stk := pushStk T.k₀ (inSym M true))
  | .loadX2 b => command (some .loadX3) (stk := pushStk T.k₀ (inSym M b))
  | .loadX3 => command (some .loadX4) (stk := pushStk T.k₀ (inSym M true))
  | .loadX4 => command (some .loadX5) (stk := pushStk T.k₀ (inSym M true))
  | .loadX5 => command (some .loadX0) (x := (none, -1)) (stk := pushStk T.k₀ (inSym M true))
  | .sim q v moved =>
    match hq : q.1 with
    | .push k f q' =>
      have hq' : q' ∈ allStmts T :=
        mem_allStmts_of_mem_stmts₁ q.2 (by
          classical
          rw [hq]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
      let a : Sym T k := ⟨f v, push_mem_relevant_of_mem_allStmts (hq ▸ q.2) v⟩
      command (some (.sim ⟨q', hq'⟩ v false)) (stk := pushStk k a)
    | .peek k f q' =>
      have hq' : q' ∈ allStmts T :=
        mem_allStmts_of_mem_stmts₁ q.2 (by
          classical
          rw [hq]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
      if moved then
        let o := readSym k (rStk k)
        command (some (.sim ⟨q', hq'⟩ (f v (o.map Subtype.val)) false)) (stk := moveStk k 1)
      else
        command (some (.sim q v true)) (stk := moveStk k (-1))
    | .pop k f q' =>
      have hq' : q' ∈ allStmts T :=
        mem_allStmts_of_mem_stmts₁ q.2 (by
          classical
          rw [hq]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
      if moved then
        match readSym k (rStk k) with
        | none => command (some (.sim ⟨q', hq'⟩ (f v none) false)) (stk := moveStk k 1)
        | some a => command (some (.sim ⟨q', hq'⟩ (f v (some a.val)) false)) (stk := eraseStk k)
      else
        command (some (.sim q v true)) (stk := moveStk k (-1))
    | .load a q' =>
      have hq' : q' ∈ allStmts T :=
        mem_allStmts_of_mem_stmts₁ q.2 (by
          classical
          rw [hq]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
      command (some (.sim ⟨q', hq'⟩ (a v) false))
    | .branch f q₁ q₂ =>
      have hq₁ : q₁ ∈ allStmts T :=
        mem_allStmts_of_mem_stmts₁ q.2 (by
          classical
          rw [hq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
      have hq₂ : q₂ ∈ allStmts T :=
        mem_allStmts_of_mem_stmts₁ q.2 (by
          classical
          rw [hq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))
      command (some (.sim (if f v then ⟨q₁, hq₁⟩ else ⟨q₂, hq₂⟩) v false))
    | .goto f =>
      command (some (.sim ⟨T.m (f v), mem_allStmts_m T (f v)⟩ v false))
    | .halt =>
      command (some .readOut) (stk := moveStk T.k₁ (-1))
  | .readOut =>
    match readSym T.k₁ (rStk T.k₁) with
    | some a =>
      let next := if M.outputAlphabet a.val then Control.incCount else Control.incW
      command (some next) (stk := eraseStk T.k₁)
    | none =>
      command (some .incW) (stk := moveStk T.k₁ 1)
  | .incCount =>
    match rCnt with
    | some true => command (some .incCount) (cnt := (some (some false), 1))
    | _ => command (some .rewindCount) (cnt := (some (some true), -1))
  | .rewindCount =>
    match rCnt with
    | some _ => command (some .rewindCount) (cnt := (none, -1))
    | none => command (some .incW) (cnt := (none, 1))
  | .incW =>
    match rW with
    | some false => command (some .rewindW) (w := (some (some true), -1))
    | some true => command (some .incW) (w := (some (some false), 1))
    | none => command (some (.cmp true))
  | .rewindW =>
    match rW with
    | some _ => command (some .rewindW) (w := (none, -1))
    | none => command (some .loadWSeek) (w := (none, 1))
  | .cmp le =>
    match rK, rCnt with
    | none, none => command none (out := some le)
    | ok, oc =>
      let bk := ok.getD false
      let bc := oc.getD false
      let le' := if bk == bc then le else bc
      command (some (.cmp le')) (k := (none, 1)) (cnt := (none, 1))

def machine {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ) :
    MultiTapeTM (ntapes M.tm p.natDegree) Bool (Control M.tm p) :=
  MultiTapeTM.ofTr .parse0 (transition M p)

-- Section 4: Configuration views, tape updates, and windowed reachability

@[ext]
structure WorkState (T : FinTM2) (D : ℕ) where
  xTape : ℤ → Option Bool
  xPos : ℤ
  kTape : ℤ → Option Bool
  kPos : ℤ
  wTape : ℤ → Option Bool
  wPos : ℤ
  cntTape : ℤ → Option Bool
  cntPos : ℤ
  ctrTape : Fin D → ℤ → Option Bool
  ctrPos : Fin D → ℤ
  stkTape : ∀ k : T.K, Sym T k → ℤ → Option Bool
  stkPos : T.K → ℤ

abbrev SimCfg (T : FinTM2) (p : Polynomial ℕ) (y : List Bool) :=
  Cfg (ntapes T p.natDegree) Bool (Control T p) y

def view {T : FinTM2} {p : Polynomial ℕ} {y : List Bool}
    (q : Option (Control T p)) (ip : Fin (y.length + 2)) (ws : WorkState T p.natDegree)
    (out : List Bool := []) : SimCfg T p y :=
  ⟨q, ip,
    tapeFn ws.xTape ws.kTape ws.wTape ws.cntTape ws.ctrTape ws.stkTape,
    tapeFn ws.xPos ws.kPos ws.wPos ws.cntPos ws.ctrPos (fun k _ => ws.stkPos k),
    out⟩

def initWorkState (T : FinTM2) (D : ℕ) : WorkState T D where
  xTape := listTape []
  xPos := 0
  kTape := listTape []
  kPos := 0
  wTape := listTape []
  wPos := 0
  cntTape := listTape []
  cntPos := 0
  ctrTape := fun _ => listTape []
  ctrPos := fun _ => 0
  stkTape := fun _ _ => fun _ => none
  stkPos := fun _ => 0

private theorem listTape_nil : listTape [] = fun _ => none := by
  funext z; cases z <;> rfl

theorem stkTape_nil {T : FinTM2} {k : T.K} (a : Sym T k) :
    stkTape ([] : List (Sym T k)) a = fun _ => none := by
  funext z; cases z <;> rfl

private theorem initCfg_eq_view {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ) (y : List Bool) :
    (machine M p).initCfg y = view (some .parse0) 1 (initWorkState M.tm p.natDegree) [] := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i
    obtain ⟨tid, rfl⟩ := (tIdx M.tm p.natDegree).surjective i
    rcases tid with f | (j | ⟨k, a⟩)
    · fin_cases f <;> simp [MultiTapeNTM.initCfg, Cfg.init, view, tapeFn, initWorkState,
        listTape_nil]
    · simp [MultiTapeNTM.initCfg, Cfg.init, view, tapeFn, initWorkState, listTape_nil]
    · simp [MultiTapeNTM.initCfg, Cfg.init, view, tapeFn, initWorkState]
  · funext i
    obtain ⟨tid, rfl⟩ := (tIdx M.tm p.natDegree).surjective i
    rcases tid with f | (j | ⟨k, a⟩)
    · fin_cases f <;> simp [MultiTapeNTM.initCfg, Cfg.init, view, tapeFn, initWorkState]
    · simp [MultiTapeNTM.initCfg, Cfg.init, view, tapeFn, initWorkState]
    · simp [MultiTapeNTM.initCfg, Cfg.init, view, tapeFn, initWorkState]

def writeCell (o : Option (Option Bool)) (t : ℤ → Option Bool) (z : ℤ) :
    ℤ → Option Bool :=
  match o with
  | none => t
  | some s => Function.update t z s

theorem tapeFn_apply_tX {T : FinTM2} {D : ℕ} {α : Type*}
    (x k w cnt : α) (ctr : Fin D → α) (stk : ∀ k : T.K, Sym T k → α) :
    tapeFn x k w cnt ctr stk (tIdx T D tX) = x := by
  simp [tapeFn]

theorem tapeFn_apply_tK {T : FinTM2} {D : ℕ} {α : Type*}
    (x k w cnt : α) (ctr : Fin D → α) (stk : ∀ k : T.K, Sym T k → α) :
    tapeFn x k w cnt ctr stk (tIdx T D tK) = k := by
  simp [tapeFn]

theorem tapeFn_apply_tW {T : FinTM2} {D : ℕ} {α : Type*}
    (x k w cnt : α) (ctr : Fin D → α) (stk : ∀ k : T.K, Sym T k → α) :
    tapeFn x k w cnt ctr stk (tIdx T D tW) = w := by
  simp [tapeFn]

theorem tapeFn_apply_tCnt {T : FinTM2} {D : ℕ} {α : Type*}
    (x k w cnt : α) (ctr : Fin D → α) (stk : ∀ k : T.K, Sym T k → α) :
    tapeFn x k w cnt ctr stk (tIdx T D tCnt) = cnt := by
  simp [tapeFn]

theorem tapeFn_apply_tCtr {T : FinTM2} {D : ℕ} {α : Type*}
    (x k w cnt : α) (ctr : Fin D → α) (stk : ∀ k : T.K, Sym T k → α) (j : Fin D) :
    tapeFn x k w cnt ctr stk (tIdx T D (tCtr j)) = ctr j := by
  simp [tapeFn]

theorem tapeFn_apply_tStk {T : FinTM2} {D : ℕ} {α : Type*}
    (x k w cnt : α) (ctr : Fin D → α) (stk : ∀ k : T.K, Sym T k → α) (k' : T.K) (a : Sym T k') :
    tapeFn x k w cnt ctr stk (tIdx T D (tStk k' a)) = stk k' a := by
  simp [tapeFn]

private theorem workTapeSymbols_view {T : FinTM2} {p : Polynomial ℕ} {y : List Bool}
    (q : Option (Control T p)) (ip : Fin (y.length + 2)) (ws : WorkState T p.natDegree)
    (out : List Bool) :
    (view q ip ws out).workTapeSymbols =
      tapeFn (ws.xTape ws.xPos) (ws.kTape ws.kPos) (ws.wTape ws.wPos) (ws.cntTape ws.cntPos)
        (fun j => ws.ctrTape j (ws.ctrPos j)) (fun k a => ws.stkTape k a (ws.stkPos k)) := by
  funext i
  obtain ⟨tid, rfl⟩ := (tIdx T p.natDegree).surjective i
  rcases tid with f | (j | ⟨k, a⟩)
  · fin_cases f <;> simp [view, Cfg.workTapeSymbols, tapeFn]
  · simp [view, Cfg.workTapeSymbols, tapeFn]
  · simp [view, Cfg.workTapeSymbols, tapeFn]

theorem step_view {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ) {y : List Bool}
    (q : Control M.tm p) (ip : Fin (y.length + 2)) (ws : WorkState M.tm p.natDegree)
    (out : List Bool) :
    (machine M p).step (view (some q) ip ws out) =
      (transition M p q (view (some q) ip ws out).inputSymbol
        (tapeFn (ws.xTape ws.xPos) (ws.kTape ws.kPos) (ws.wTape ws.wPos) (ws.cntTape ws.cntPos)
          (fun j => ws.ctrTape j (ws.ctrPos j))
          (fun k a => ws.stkTape k a (ws.stkPos k)))).apply (view (some q) ip ws out) := by
  rw [machine, Cslib.Turing.MultiTapeTM.step_ofTr]
  simp only [Cslib.Turing.MultiTapeTM.stepWith, workTapeSymbols_view]
  rfl

theorem command_apply_view {T : FinTM2} {p : Polynomial ℕ} {y : List Bool}
    {q : Option (Control T p)} {q' : Option (Control T p)} {ip ip' : Fin (y.length + 2)}
    {ws ws' : WorkState T p.natDegree} {out : List Bool} {d : SignType}
    {x k w cnt : WriteMove} {ctr : Fin p.natDegree → WriteMove}
    {stk : ∀ k : T.K, Sym T k → WriteMove} {out' : Option Bool}
    (hip : moveInputPos ip d = ip')
    (hxT : writeCell x.1 ws.xTape ws.xPos = ws'.xTape)
    (hxP : ws.xPos + x.2.cast = ws'.xPos)
    (hkT : writeCell k.1 ws.kTape ws.kPos = ws'.kTape)
    (hkP : ws.kPos + k.2.cast = ws'.kPos)
    (hwT : writeCell w.1 ws.wTape ws.wPos = ws'.wTape)
    (hwP : ws.wPos + w.2.cast = ws'.wPos)
    (hcntT : writeCell cnt.1 ws.cntTape ws.cntPos = ws'.cntTape)
    (hcntP : ws.cntPos + cnt.2.cast = ws'.cntPos)
    (hctrT : ∀ j, writeCell (ctr j).1 (ws.ctrTape j) (ws.ctrPos j) = ws'.ctrTape j)
    (hctrP : ∀ j, ws.ctrPos j + (ctr j).2.cast = ws'.ctrPos j)
    (hstkT : ∀ k' a, writeCell (stk k' a).1 (ws.stkTape k' a) (ws.stkPos k') = ws'.stkTape k' a)
    (hstkP : ∀ k' a, ws.stkPos k' + (stk k' a).2.cast = ws'.stkPos k') :
    (command q' d x k w cnt ctr stk out').apply (view q ip ws out) =
      view q' ip' ws' (out ++ out'.toList) := by
  refine Cfg.ext rfl hip ?_ ?_ rfl
  · funext i
    obtain ⟨tid, rfl⟩ := (tIdx T p.natDegree).surjective i
    rcases tid with f | (j | ⟨k', a⟩)
    · fin_cases f
      · cases h : x.1 <;> simpa [Action.apply, command, view, tapeFn, writeCell, h] using hxT
      · cases h : k.1 <;> simpa [Action.apply, command, view, tapeFn, writeCell, h] using hkT
      · cases h : w.1 <;> simpa [Action.apply, command, view, tapeFn, writeCell, h] using hwT
      · cases h : cnt.1 <;> simpa [Action.apply, command, view, tapeFn, writeCell, h] using hcntT
    · cases h : (ctr j).1 <;>
        simpa [Action.apply, command, view, tapeFn, writeCell, h] using hctrT j
    · cases h : (stk k' a).1 <;>
        simpa [Action.apply, command, view, tapeFn, writeCell, h] using hstkT k' a
  · funext i
    obtain ⟨tid, rfl⟩ := (tIdx T p.natDegree).surjective i
    rcases tid with f | (j | ⟨k', a⟩)
    · fin_cases f
      · simpa [Action.apply, command, view, tapeFn] using hxP
      · simpa [Action.apply, command, view, tapeFn] using hkP
      · simpa [Action.apply, command, view, tapeFn] using hwP
      · simpa [Action.apply, command, view, tapeFn] using hcntP
    · simpa [Action.apply, command, view, tapeFn] using hctrP j
    · simpa [Action.apply, command, view, tapeFn] using hstkP k' a

theorem listTape_at_nat (l : List Bool) (n : ℕ) : listTape l (n : ℤ) = l[n]? := rfl

theorem listTape_at_neg_one (l : List Bool) : listTape l (-1) = none := rfl

theorem listTape_at_len (l : List Bool) : listTape l (l.length : ℤ) = none := by
  simp [listTape_at_nat]

theorem listTape_update_append (l : List Bool) (b : Bool) :
    Function.update (listTape l) (l.length : ℤ) (some b) = listTape (l ++ [b]) := by
  funext z
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Function.update]
    by_cases h : (n : ℤ) = (l.length : ℤ)
    · have hn : n = l.length := Int.ofNat.inj h
      subst hn
      simp [listTape]
    · have hn : n ≠ l.length := fun he => h (by rw [he])
      rw [dite_eq_right h]
      simp only [listTape]
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · rw [List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  | negSucc n =>
    have hne : Int.negSucc n ≠ (l.length : ℤ) := by omega
    simp [Function.update, hne, listTape]

theorem listTape_update_mid (pre suf : List Bool) (b b' : Bool) :
    Function.update (listTape (pre ++ b :: suf)) (pre.length : ℤ) (some b') =
      listTape (pre ++ b' :: suf) := by
  funext z
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Function.update]
    by_cases h : (n : ℤ) = (pre.length : ℤ)
    · have hn : n = pre.length := Int.ofNat.inj h
      subst hn
      simp [listTape]
    · have hn : n ≠ pre.length := fun he => h (by rw [he])
      rw [dite_eq_right h]
      simp only [listTape]
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have hsub : n - pre.length = (n - pre.length - 1) + 1 := by omega
        rw [hsub]
        rfl
  | negSucc n =>
    have hne : Int.negSucc n ≠ (pre.length : ℤ) := by omega
    simp [Function.update, hne, listTape]

open scoped Classical in
theorem stkTape_push {T : FinTM2} {k : T.K} (s : List (Sym T k)) (a b : Sym T k) :
    writeCell (if b = a then some (some true) else none) (stkTape s b) (s.length : ℤ) =
      stkTape (a :: s) b := by
  funext z
  cases z with
  | ofNat n =>
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, writeCell, Function.update, Int.ofNat_eq_natCast]
      by_cases hn : (n : ℤ) = (s.length : ℤ)
      · have hne : n = s.length := Int.ofNat.inj hn
        subst hne
        simp only [↓reduceDIte, stkTape, List.reverse_cons,
          List.getElem?_append_right (show s.reverse.length ≤ s.length by simp),
          List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, ↓reduceIte]
      · have hne : n ≠ s.length := fun h => hn (by rw [h])
        rw [dite_eq_right hn]
        simp only [stkTape, List.reverse_cons]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [List.getElem?_append_left (by simp [hlt])]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · simp only [hba, ↓reduceIte, writeCell, stkTape, List.reverse_cons]
      rcases lt_trichotomy n s.length with hlt | rfl | hgt
      · rw [List.getElem?_append_left (by simp [hlt])]
      · rw [List.getElem?_eq_none (by simp),
          List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self,
          List.getElem?_cons_zero]
        have : some a ≠ some b := fun h => hba (Option.some.inj h).symm
        simp [this]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  | negSucc n =>
    by_cases hba : b = a
    · subst hba
      have hne : Int.negSucc n ≠ (s.length : ℤ) := by omega
      simp [writeCell, Function.update, hne, stkTape]
    · simp [writeCell, hba, stkTape]

theorem stkTape_erase {T : FinTM2} {k : T.K} (b : Sym T k) (rest : List (Sym T k))
    (a : Sym T k) :
    Function.update (stkTape (b :: rest) a) (rest.length : ℤ) none = stkTape rest a := by
  classical
  funext z
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Function.update]
    by_cases hn : (n : ℤ) = (rest.length : ℤ)
    · have hne : n = rest.length := Int.ofNat.inj hn
      subst hne
      simp [stkTape]
    · have hne : n ≠ rest.length := fun h => hn (by rw [h])
      rw [dite_eq_right hn]
      simp only [stkTape, List.reverse_cons]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [List.getElem?_append_left (by simp [hlt])]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  | negSucc n =>
    have hne : Int.negSucc n ≠ (rest.length : ℤ) := by omega
    simp [Function.update, hne, stkTape]

def HeadsInWindow {T : FinTM2} {D : ℕ} (S : ℕ) (ws : WorkState T D) : Prop :=
  ws.xPos ∈ window S ∧ ws.kPos ∈ window S ∧ ws.wPos ∈ window S ∧ ws.cntPos ∈ window S ∧
    (∀ j, ws.ctrPos j ∈ window S) ∧ (∀ k, ws.stkPos k ∈ window S)

private theorem workTapePos_mem_window_of_headsInWindow {T : FinTM2} {p : Polynomial ℕ}
    {y : List Bool} {S : ℕ} {q : Option (Control T p)} {ip : Fin (y.length + 2)}
    {ws : WorkState T p.natDegree} {out : List Bool} (h : HeadsInWindow S ws) :
    ∀ i, (view q ip ws out).workTapePos i ∈ window S := by
  intro i
  obtain ⟨tid, rfl⟩ := (tIdx T p.natDegree).surjective i
  rcases tid with f | (j | ⟨k, a⟩)
  · fin_cases f
    · simpa [view, tapeFn] using h.1
    · simpa [view, tapeFn] using h.2.1
    · simpa [view, tapeFn] using h.2.2.1
    · simpa [view, tapeFn] using h.2.2.2.1
  · simpa [view, tapeFn] using h.2.2.2.2.1 j
  · simpa [view, tapeFn] using h.2.2.2.2.2 k

def ReachesInWindow {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ) {y : List Bool}
    (S : ℕ) (c₁ c₂ : SimCfg M.tm p y) : Prop :=
  ∃ path : (machine M p).RunPath y, path.head = c₁ ∧ path.last = c₂ ∧ path.InWindow S

theorem ReachesInWindow.refl {R : List Bool × List Bool → Bool}
    {M : TM2ComputableInPolyTime bitEncode bitEncode R} {p : Polynomial ℕ} {y : List Bool}
    {S : ℕ} {q : Option (Control M.tm p)} {ip : Fin (y.length + 2)}
    {ws : WorkState M.tm p.natDegree} {out : List Bool} (hw : HeadsInWindow S ws) :
    ReachesInWindow M p S (view q ip ws out) (view q ip ws out) := by
  refine ⟨.singleton _ (view q ip ws out), Eq.refl _, Eq.refl _, fun c hc => ?_⟩
  obtain ⟨j, rfl⟩ := hc
  exact workTapePos_mem_window_of_headsInWindow hw

theorem ReachesInWindow.join {R : List Bool × List Bool → Bool}
    {M : TM2ComputableInPolyTime bitEncode bitEncode R} {p : Polynomial ℕ} {y : List Bool}
    {S : ℕ} {c₁ c₂ c₃ : SimCfg M.tm p y}
    (h₁ : ReachesInWindow M p S c₁ c₂) (h₂ : ReachesInWindow M p S c₂ c₃) :
    ReachesInWindow M p S c₁ c₃ := by
  obtain ⟨p₁, hp₁, hmid₁, hw₁⟩ := h₁
  obtain ⟨p₂, hp₂, hlast₂, hw₂⟩ := h₂
  exact ⟨p₁.smash p₂ (hmid₁.trans hp₂.symm), by simpa using hp₁, by simpa using hlast₂,
    hw₁.smash hw₂⟩

theorem ReachesInWindow.single {R : List Bool × List Bool → Bool}
    {M : TM2ComputableInPolyTime bitEncode bitEncode R} {p : Polynomial ℕ} {y : List Bool}
    {S : ℕ} {q₁ q₂ : Option (Control M.tm p)} {ip₁ ip₂ : Fin (y.length + 2)}
    {ws₁ ws₂ : WorkState M.tm p.natDegree} {out₁ out₂ : List Bool}
    (hstep : (machine M p).step (view q₁ ip₁ ws₁ out₁) = view q₂ ip₂ ws₂ out₂)
    (hw₁ : HeadsInWindow S ws₁) (hw₂ : HeadsInWindow S ws₂) :
    ReachesInWindow M p S (view q₁ ip₁ ws₁ out₁) (view q₂ ip₂ ws₂ out₂) := by
  let p₀ := RelSeries.singleton ((machine M p).stepRel y) (view q₁ ip₁ ws₁ out₁)
  have hs : (machine M p).Step p₀.last (view q₂ ip₂ ws₂ out₂) := MultiTapeTM.step_iff.mpr hstep
  refine ⟨p₀.snoc _ hs, by simp [p₀], by simp, fun c hc => ?_⟩
  rcases RelSeries.mem_snoc.mp hc with h | rfl
  · obtain ⟨j, rfl⟩ := h
    exact workTapePos_mem_window_of_headsInWindow hw₁
  · exact workTapePos_mem_window_of_headsInWindow hw₂

private theorem mem_window_of_bounds {S : ℕ} {z : ℤ} (h₁ : -(S : ℤ) ≤ z) (h₂ : z ≤ S) :
    z ∈ window S := by
  simp only [window, Finset.mem_Icc]
  exact ⟨h₁, h₂⟩

-- Section 5: Phase 1 (Parsing `y`, copying `k`, rewinding)

def parseWorkState (T : FinTM2) (D : ℕ) (pre : List Bool) : WorkState T D :=
  { initWorkState T D with
    xTape := listTape pre
    xPos := pre.length
    ctrTape := fun _ => listTape (List.replicate pre.length true)
    ctrPos := fun _ => pre.length }

def afterParseWS (T : FinTM2) (D : ℕ) (x kBits : List Bool) : WorkState T D :=
  { initWorkState T D with
    xTape := listTape x
    kTape := listTape kBits
    ctrTape := fun _ => listTape (List.replicate x.length true) }

private theorem parseWorkState_inWindow {T : FinTM2} {D S : ℕ} {pre : List Bool}
    (h : pre.length ≤ S) : HeadsInWindow S (parseWorkState T D pre) := by
  simp only [HeadsInWindow, window, Finset.mem_Icc, parseWorkState, initWorkState]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩

def mkIp (y : List Bool) (pos : ℕ) (h : pos ≤ y.length) : Fin (y.length + 2) :=
  ⟨1 + pos, by omega⟩

private theorem inputSymbol_mkIp_lt {T : FinTM2} {p : Polynomial ℕ} {y : List Bool}
    {pos : ℕ} (h : pos < y.length) (q : Option (Control T p))
    (ws : WorkState T p.natDegree) (out : List Bool) :
    (view q (mkIp y pos h.le) ws out).inputSymbol = some (y[pos]'h) :=
  inputSymbolInner pos rfl h

private theorem inputSymbol_mkIp_end {T : FinTM2} {p : Polynomial ℕ} {y : List Bool}
    (q : Option (Control T p)) (ws : WorkState T p.natDegree) (out : List Bool) :
    (view q (mkIp y y.length le_rfl) ws out).inputSymbol = none := by
  apply inputSymbol_eq_none_of_boundary
  right
  simp [view, mkIp]; omega

private theorem moveInputPos_mkIp {y : List Bool} {pos : ℕ} (h : pos < y.length) :
    moveInputPos (mkIp y pos h.le) 1 = mkIp y (pos + 1) h := by
  have hne : (mkIp y pos h.le).val ≠ y.length + 1 := by simp [mkIp]; omega
  change moveInputPos (mkIp y pos h.le) SignType.pos = _
  rw [moveInputPos_pos_of_ne_right _ hne]
  apply Fin.ext
  simp [mkIp]; omega

private theorem parse_adv_step {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    (y : List Bool) (pos : ℕ) {S : ℕ} (h : pos < y.length)
    (q q' : Control M.tm p) {ws : WorkState M.tm p.natDegree} (hw : HeadsInWindow S ws)
    (htr : transition M p q (some (y[pos]'h))
      (tapeFn (ws.xTape ws.xPos) (ws.kTape ws.kPos) (ws.wTape ws.wPos) (ws.cntTape ws.cntPos)
        (fun j => ws.ctrTape j (ws.ctrPos j)) (fun k a => ws.stkTape k a (ws.stkPos k))) =
      command (some q') (d := 1)) :
    ReachesInWindow M p S (view (some q) (mkIp y pos h.le) ws [])
      (view (some q') (mkIp y (pos + 1) h) ws []) := by
  apply ReachesInWindow.single _ hw hw
  rw [step_view, inputSymbol_mkIp_lt h, htr]
  exact command_apply_view (moveInputPos_mkIp h)
    rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
    (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)

private theorem parse_halt_false {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    (y : List Bool) (pos : ℕ) {S : ℕ} (h : pos ≤ y.length)
    (q : Control M.tm p) {ws : WorkState M.tm p.natDegree} (hw : HeadsInWindow S ws)
    (htr : transition M p q ((view (some q) (mkIp y pos h) ws []).inputSymbol)
      (tapeFn (ws.xTape ws.xPos) (ws.kTape ws.kPos) (ws.wTape ws.wPos) (ws.cntTape ws.cntPos)
        (fun j => ws.ctrTape j (ws.ctrPos j)) (fun k a => ws.stkTape k a (ws.stkPos k))) =
      command none (out := some false)) :
    ReachesInWindow M p S (view (some q) (mkIp y pos h) ws [])
      (view none (mkIp y pos h) ws [false]) := by
  apply ReachesInWindow.single _ hw hw
  rw [step_view, htr]
  exact command_apply_view (moveInputPos_zero _)
    rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
    (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)

private theorem parse3_step {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    (y pre : List Bool) (pos : ℕ) {S : ℕ} (h : pos < y.length) (hS : pre.length + 1 ≤ S) :
    ReachesInWindow M p S
      (view (some .parse3) (mkIp y pos h.le) (parseWorkState M.tm p.natDegree pre) [])
      (view (some .parse4) (mkIp y (pos + 1) h)
        (parseWorkState M.tm p.natDegree (pre ++ [y[pos]'h])) []) := by
  have hw0 := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S) (pre := pre)
    (by omega)
  have hw1 := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S)
    (pre := pre ++ [y[pos]'h]) (by simp; omega)
  apply ReachesInWindow.single _ hw0 hw1
  rw [step_view, inputSymbol_mkIp_lt h]
  refine command_apply_view (moveInputPos_mkIp h)
    (listTape_update_append pre (y[pos]'h)) (by simp [parseWorkState])
    rfl (by simp [parseWorkState]) rfl (by simp [parseWorkState]) rfl (by simp [parseWorkState])
    (fun _ => by
      change Function.update (listTape (List.replicate pre.length true)) (pre.length : ℤ)
        (some true) = listTape (List.replicate (pre ++ [y[pos]'h]).length true)
      have hupd := listTape_update_append (List.replicate pre.length true) true
      simp only [List.length_replicate, ← List.replicate_succ'] at hupd
      simpa [List.length_append] using hupd)
    (fun _ => by simp [parseWorkState])
    (fun _ _ => rfl) (fun _ _ => by simp [parseWorkState])

theorem length_flatten_xBitEnc (l : List Bool) :
    (l.map xBitEnc).flatten.length = 6 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, ih]
    simp [xBitEnc]; omega

private theorem parse_block_step {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y pre rem : List Bool} {b : Bool} {S : ℕ}
    (hy : y = (pre.map xBitEnc).flatten ++ xBitEnc b ++ rem)
    (hS : pre.length + 1 ≤ S) :
    let pos := (pre.map xBitEnc).flatten.length
    have hpos : pos + 6 ≤ y.length := by rw [hy]; simp [pos, xBitEnc]
    ReachesInWindow M p S
      (view (some .parse0) (mkIp y pos (by omega)) (parseWorkState M.tm p.natDegree pre) [])
      (view (some .parse0) (mkIp y (pos + 6) hpos)
        (parseWorkState M.tm p.natDegree (pre ++ [b])) []) := by
  intro pos hpos
  have hy' : y = (pre.map xBitEnc).flatten ++ (xBitEnc b ++ rem) := by
    simpa [List.append_assoc] using hy
  have hg0 : y[pos]'(by omega) = true := by simp [hy', pos, xBitEnc]
  have hg1 : y[pos + 1]'(by omega) = true := by simp [hy', pos, xBitEnc]
  have hg2 : y[pos + 2]'(by omega) = true := by simp [hy', pos, xBitEnc]
  have hg3 : y[pos + 3]'(by omega) = b := by simp [hy', pos, xBitEnc]
  have hg4 : y[pos + 4]'(by omega) = true := by simp [hy', pos, xBitEnc]
  have hg5 : y[pos + 5]'(by omega) = false := by simp [hy', pos, xBitEnc]
  have hw0 := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S) (pre := pre)
    (by omega)
  have hw1 := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S) (pre := pre ++ [b])
    (by simp; omega)
  have s0 := parse_adv_step M p y pos (by omega) .parse0 .parse1 hw0 (by simp [transition, hg0])
  have s1 := parse_adv_step M p y (pos + 1) (by omega) .parse1 .parse2 hw0
    (by simp [transition, hg1])
  have s2 := parse_adv_step M p y (pos + 2) (by omega) .parse2 .parse3 hw0
    (by simp [transition, hg2])
  have s3 := parse3_step M p y pre (pos + 3) (by omega) hS
  rw [hg3] at s3
  have s4 := parse_adv_step M p y (pos + 4) (by omega) .parse4 .parse5 hw1
    (by simp [transition, hg4])
  have s5 := parse_adv_step M p y (pos + 5) (by omega) .parse5 .parse0 hw1
    (by simp [transition, hg5])
  exact s0.join (s1.join (s2.join (s3.join (s4.join s5))))

theorem parse_valid_prefix {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y rest : List Bool} {S : ℕ} (x : List Bool)
    (hy : y = delimit (bitEncode x) ++ rest) (hS : x.length ≤ S) :
    ReachesInWindow M p S ((machine M p).initCfg y)
      (view (some (.copyK false))
        (mkIp y (delimit (bitEncode x)).length (by rw [hy, List.length_append]; omega))
        (parseWorkState M.tm p.natDegree x) []) := by
  have hwalk : ∀ (pre suf : List Bool)
      (hy' : y = (pre.map xBitEnc).flatten ++ (suf.map xBitEnc).flatten ++ false :: rest),
      pre.length + suf.length ≤ S →
      ReachesInWindow M p S
        (view (some .parse0)
          (mkIp y (pre.map xBitEnc).flatten.length (by rw [hy']; simp))
          (parseWorkState M.tm p.natDegree pre) [])
        (view (some .parse0)
          (mkIp y ((pre ++ suf).map xBitEnc).flatten.length (by
            rw [hy', List.map_append, List.flatten_append]; simp))
          (parseWorkState M.tm p.natDegree (pre ++ suf)) []) := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro hy' hlen
      simpa using ReachesInWindow.refl (M := M) (p := p) (S := S)
        (parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S) (pre := pre)
          (by simpa using hlen))
    | cons b t ih =>
      intro hy' hlen
      have h1 := parse_block_step M p (pre := pre) (b := b) (S := S)
        (rem := (t.map xBitEnc).flatten ++ false :: rest)
        (by simpa [List.append_assoc] using hy') (by simp only [List.length_cons] at hlen; omega)
      have hlenEq : ((pre ++ [b]).map xBitEnc).flatten.length =
          (pre.map xBitEnc).flatten.length + 6 := by
        simp only [length_flatten_xBitEnc, List.length_append, List.length_singleton]; omega
      have h2 := ih (pre ++ [b])
        (by simpa [List.map_append, List.flatten_append, List.append_assoc] using hy')
        (by simp at hlen ⊢; omega)
      have hjoin : ReachesInWindow M p S
          (view (some .parse0) (mkIp y (pre.map xBitEnc).flatten.length (by rw [hy']; simp))
            (parseWorkState M.tm p.natDegree pre) [])
          (view (some .parse0)
            (mkIp y (((pre ++ [b]) ++ t).map xBitEnc).flatten.length
              (by rw [hy', List.map_append, List.flatten_append]; simp))
            (parseWorkState M.tm p.natDegree ((pre ++ [b]) ++ t)) []) := by
        refine h1.join ?_
        convert h2 using 2
        apply Fin.ext; simp [mkIp, xBitEnc]
      simpa [List.append_assoc] using hjoin
  have hy' : y = (([] : List Bool).map xBitEnc).flatten ++ (x.map xBitEnc).flatten ++
      false :: rest := by
    simpa [delimit_bitEncode_listBool, List.append_assoc] using hy
  have h1 := hwalk [] x hy' (by simpa using hS)
  have hinit : (machine M p).initCfg y =
      view (some .parse0) (mkIp y (([] : List Bool).map xBitEnc).flatten.length (by simp))
        (parseWorkState M.tm p.natDegree []) [] := by
    rw [initCfg_eq_view]; rfl
  rw [hinit]
  have hyEnd : y = (x.map xBitEnc).flatten ++ false :: rest := by
    simpa [delimit_bitEncode_listBool, List.append_assoc] using hy
  let posEnd := (x.map xBitEnc).flatten.length
  have hltEnd : posEnd < y.length := by rw [hyEnd, List.length_append]; simp [posEnd]
  have hgEnd : y[posEnd]'hltEnd = false := by simp [hyEnd, posEnd]
  have hw := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S) (pre := x) hS
  have hstep := parse_adv_step M p y posEnd hltEnd .parse0 (.copyK false) hw
    (by simp [transition, hgEnd])
  have hlenD : (delimit (bitEncode x)).length = posEnd + 1 := by
    simp [delimit_bitEncode_listBool, posEnd]
  have h1' : ReachesInWindow M p S
      (view (some .parse0) (mkIp y (([] : List Bool).map xBitEnc).flatten.length (by simp))
        (parseWorkState M.tm p.natDegree []) [])
      (view (some .parse0) (mkIp y posEnd hltEnd.le)
        (parseWorkState M.tm p.natDegree x) []) := by
    simpa [posEnd] using h1
  refine h1'.join ?_
  convert hstep using 2
  apply Fin.ext; simp [mkIp, hlenD]

theorem parse_reject_invalid {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y : List Bool} {S : ℕ}
    (hbad : bitDecode (α := List Bool × ℕ) y = none) (hS : y.length + 1 ≤ S) :
    ∃ ip ws, ReachesInWindow M p S ((machine M p).initCfg y) (view none ip ws [false]) := by
  have haux : ∀ (n : ℕ) (pre rem : List Bool) (hy : y = (pre.map xBitEnc).flatten ++ rem),
      rem.length ≤ n → pre.length + rem.length ≤ S →
      ∃ ip ws, ReachesInWindow M p S
        (view (some .parse0) (mkIp y (pre.map xBitEnc).flatten.length (by rw [hy]; simp))
          (parseWorkState M.tm p.natDegree pre) [])
        (view none ip ws [false]) := by
    intro n
    induction n with
    | zero =>
      intro pre rem hy hlen hle
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hw := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S) (pre := pre)
        (by omega)
      have hyl : (pre.map xBitEnc).flatten.length = y.length := by simp [hy]
      refine ⟨_, _, parse_halt_false M p y (pre.map xBitEnc).flatten.length
        (by omega) .parse0 hw ?_⟩
      have hinp : (view (some (Control.parse0 (T := M.tm) (p := p)))
          (mkIp y (pre.map xBitEnc).flatten.length (by omega))
          (parseWorkState M.tm p.natDegree pre) []).inputSymbol = none := by
        have hmk : mkIp y (pre.map xBitEnc).flatten.length (by omega) = mkIp y y.length le_rfl := by
          apply Fin.ext; simp [mkIp, hyl]
        rw [hmk]
        exact inputSymbol_mkIp_end _ _ _
      rw [hinp]; rfl
    | succ n ih =>
      intro pre rem hy hlen hle
      let pos := (pre.map xBitEnc).flatten.length
      have hw0 := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S) (pre := pre)
        (by omega)
      have hget : ∀ (k : ℕ) (hk : k < rem.length),
          y[pos + k]'(by rw [hy, List.length_append]; omega) = rem[k]'hk :=
        fun k hk => by simp [hy, pos]
      have hEnd : ∀ (k : ℕ) (hk : rem.length = k) (q : Control M.tm p)
          (ws : WorkState M.tm p.natDegree),
          Cfg.inputSymbol
            (view (some q) (mkIp y (pos + k) (by rw [hy, List.length_append, hk])) ws []) =
            none := by
        intro k hk q ws
        have hyl : pos + k = y.length := by rw [hy, List.length_append, hk]
        have hmk : mkIp y (pos + k) (by rw [hy, List.length_append, hk]) =
            mkIp y y.length le_rfl := by
          apply Fin.ext; simp [mkIp, hyl]
        rw [hmk]
        exact inputSymbol_mkIp_end _ _ _
      match rem, hy, hlen, hle, hget, hEnd with
      | [], hy, _, _, _, hEnd =>
        refine ⟨_, _, parse_halt_false M p y pos (by rw [hy]; simp [pos]) .parse0 hw0 ?_⟩
        have := hEnd 0 rfl .parse0 (parseWorkState M.tm p.natDegree pre)
        simp only [Nat.add_zero] at this; rw [this]; rfl
      | false :: rest, hy, _, _, _, _ =>
        exfalso
        have hvalid : bitDecode (α := List Bool × ℕ) y = some (pre, decodeNat rest) :=
          (bitDecode_pair_listBool_nat_iff y pre (decodeNat rest)).mpr
            ⟨rest, by simpa [delimit_bitEncode_listBool, List.append_assoc] using hy, rfl⟩
        rw [hvalid] at hbad; cases hbad
      | true :: [], hy, _, _, hget, hEnd =>
        have hg0 : y[pos]'(by rw [hy]; simp [pos]) = true := hget 0 (by simp)
        have s0 := parse_adv_step M p y pos (by rw [hy]; simp [pos]) .parse0 .parse1 hw0
          (by simp [transition, hg0])
        have s1 := parse_halt_false M p y (pos + 1) (by rw [hy]; simp [pos]) .parse1 hw0
          (by rw [hEnd 1 rfl]; rfl)
        exact ⟨_, _, s0.join s1⟩
      | true :: false :: r, hy, _, _, hget, _ =>
        have hg0 : y[pos]'(by rw [hy]; simp [pos]) = true := hget 0 (by simp)
        have s0 := parse_adv_step M p y pos (by rw [hy]; simp [pos]) .parse0 .parse1 hw0
          (by simp [transition, hg0])
        have s1 := parse_halt_false M p y (pos + 1) (by rw [hy]; simp [pos]) .parse1 hw0
          (by rw [inputSymbol_mkIp_lt (by rw [hy]; simp [pos])]
              simp [transition, hget 1 (by simp)])
        exact ⟨_, _, s0.join s1⟩
      | true :: true :: [], hy, _, _, hget, hEnd =>
        have hg0 : y[pos]'(by rw [hy]; simp [pos]) = true := hget 0 (by simp)
        have s0 := parse_adv_step M p y pos (by rw [hy]; simp [pos]) .parse0 .parse1 hw0
          (by simp [transition, hg0])
        have s1 := parse_adv_step M p y (pos + 1) (by rw [hy]; simp [pos]) .parse1 .parse2 hw0
          (by simp [transition, hget 1 (by simp)])
        have s2 := parse_halt_false M p y (pos + 2) (by rw [hy]; simp [pos]) .parse2 hw0
          (by rw [hEnd 2 rfl]; rfl)
        exact ⟨_, _, s0.join (s1.join s2)⟩
      | true :: true :: false :: r, hy, _, _, hget, _ =>
        have hg0 : y[pos]'(by rw [hy]; simp [pos]) = true := hget 0 (by simp)
        have s0 := parse_adv_step M p y pos (by rw [hy]; simp [pos]) .parse0 .parse1 hw0
          (by simp [transition, hg0])
        have s1 := parse_adv_step M p y (pos + 1) (by rw [hy]; simp [pos]) .parse1 .parse2 hw0
          (by simp [transition, hget 1 (by simp)])
        have s2 := parse_halt_false M p y (pos + 2) (by rw [hy]; simp [pos]) .parse2 hw0
          (by rw [inputSymbol_mkIp_lt (by rw [hy]; simp [pos])]
              simp [transition, hget 2 (by simp)])
        exact ⟨_, _, s0.join (s1.join s2)⟩
      | true :: true :: true :: [], hy, _, _, hget, hEnd =>
        have hg0 : y[pos]'(by rw [hy]; simp [pos]) = true := hget 0 (by simp)
        have s0 := parse_adv_step M p y pos (by rw [hy]; simp [pos]) .parse0 .parse1 hw0
          (by simp [transition, hg0])
        have s1 := parse_adv_step M p y (pos + 1) (by rw [hy]; simp [pos]) .parse1 .parse2 hw0
          (by simp [transition, hget 1 (by simp)])
        have s2 := parse_adv_step M p y (pos + 2) (by rw [hy]; simp [pos]) .parse2 .parse3 hw0
          (by simp [transition, hget 2 (by simp)])
        have s3 := parse_halt_false M p y (pos + 3) (by rw [hy]; simp [pos]) .parse3 hw0
          (by rw [hEnd 3 rfl]; rfl)
        exact ⟨_, _, s0.join (s1.join (s2.join s3))⟩
      | true :: true :: true :: b :: [], hy, _, hle, hget, hEnd =>
        have hg0 : y[pos]'(by rw [hy]; simp [pos]) = true := hget 0 (by simp)
        have hw1 := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S)
          (pre := pre ++ [b]) (by simp at hle ⊢; omega)
        have s0 := parse_adv_step M p y pos (by rw [hy]; simp [pos]) .parse0 .parse1 hw0
          (by simp [transition, hg0])
        have s1 := parse_adv_step M p y (pos + 1) (by rw [hy]; simp [pos]) .parse1 .parse2 hw0
          (by simp [transition, hget 1 (by simp)])
        have s2 := parse_adv_step M p y (pos + 2) (by rw [hy]; simp [pos]) .parse2 .parse3 hw0
          (by simp [transition, hget 2 (by simp)])
        have s3 := parse3_step M p y pre (pos + 3) (S := S) (by rw [hy]; simp [pos])
          (by simp at hle; omega)
        rw [hget 3 (by simp)] at s3
        have s4 := parse_halt_false M p y (pos + 4) (by rw [hy]; simp [pos]) .parse4 hw1
          (by rw [hEnd 4 rfl]; rfl)
        exact ⟨_, _, s0.join (s1.join (s2.join (s3.join s4)))⟩
      | true :: true :: true :: b :: false :: r, hy, _, hle, hget, _ =>
        have hg0 : y[pos]'(by rw [hy]; simp [pos]) = true := hget 0 (by simp)
        have hw1 := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S)
          (pre := pre ++ [b]) (by simp at hle ⊢; omega)
        have s0 := parse_adv_step M p y pos (by rw [hy]; simp [pos]) .parse0 .parse1 hw0
          (by simp [transition, hg0])
        have s1 := parse_adv_step M p y (pos + 1) (by rw [hy]; simp [pos]) .parse1 .parse2 hw0
          (by simp [transition, hget 1 (by simp)])
        have s2 := parse_adv_step M p y (pos + 2) (by rw [hy]; simp [pos]) .parse2 .parse3 hw0
          (by simp [transition, hget 2 (by simp)])
        have s3 := parse3_step M p y pre (pos + 3) (S := S) (by rw [hy]; simp [pos])
          (by simp at hle; omega)
        rw [hget 3 (by simp)] at s3
        have s4 := parse_halt_false M p y (pos + 4) (by rw [hy]; simp [pos]) .parse4 hw1
          (by rw [inputSymbol_mkIp_lt (by rw [hy]; simp [pos])]
              simp [transition, hget 4 (by simp)])
        exact ⟨_, _, s0.join (s1.join (s2.join (s3.join s4)))⟩
      | true :: true :: true :: b :: true :: [], hy, _, hle, hget, hEnd =>
        have hg0 : y[pos]'(by rw [hy]; simp [pos]) = true := hget 0 (by simp)
        have hw1 := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S)
          (pre := pre ++ [b]) (by simp at hle ⊢; omega)
        have s0 := parse_adv_step M p y pos (by rw [hy]; simp [pos]) .parse0 .parse1 hw0
          (by simp [transition, hg0])
        have s1 := parse_adv_step M p y (pos + 1) (by rw [hy]; simp [pos]) .parse1 .parse2 hw0
          (by simp [transition, hget 1 (by simp)])
        have s2 := parse_adv_step M p y (pos + 2) (by rw [hy]; simp [pos]) .parse2 .parse3 hw0
          (by simp [transition, hget 2 (by simp)])
        have s3 := parse3_step M p y pre (pos + 3) (S := S) (by rw [hy]; simp [pos])
          (by simp at hle; omega)
        rw [hget 3 (by simp)] at s3
        have s4 := parse_adv_step M p y (pos + 4) (by rw [hy]; simp [pos]) .parse4 .parse5 hw1
          (by simp [transition, hget 4 (by simp)])
        have s5 := parse_halt_false M p y (pos + 5) (by rw [hy]; simp [pos]) .parse5 hw1
          (by rw [hEnd 5 rfl]; rfl)
        exact ⟨_, _, s0.join (s1.join (s2.join (s3.join (s4.join s5))))⟩
      | true :: true :: true :: b :: true :: true :: r, hy, _, hle, hget, _ =>
        have hg0 : y[pos]'(by rw [hy]; simp [pos]) = true := hget 0 (by simp)
        have hw1 := parseWorkState_inWindow (T := M.tm) (D := p.natDegree) (S := S)
          (pre := pre ++ [b]) (by simp at hle ⊢; omega)
        have s0 := parse_adv_step M p y pos (by rw [hy]; simp [pos]) .parse0 .parse1 hw0
          (by simp [transition, hg0])
        have s1 := parse_adv_step M p y (pos + 1) (by rw [hy]; simp [pos]) .parse1 .parse2 hw0
          (by simp [transition, hget 1 (by simp)])
        have s2 := parse_adv_step M p y (pos + 2) (by rw [hy]; simp [pos]) .parse2 .parse3 hw0
          (by simp [transition, hget 2 (by simp)])
        have s3 := parse3_step M p y pre (pos + 3) (S := S) (by rw [hy]; simp [pos])
          (by simp at hle; omega)
        rw [hget 3 (by simp)] at s3
        have s4 := parse_adv_step M p y (pos + 4) (by rw [hy]; simp [pos]) .parse4 .parse5 hw1
          (by simp [transition, hget 4 (by simp)])
        have s5 := parse_halt_false M p y (pos + 5) (by rw [hy]; simp [pos]) .parse5 hw1
          (by rw [inputSymbol_mkIp_lt (by rw [hy]; simp [pos])]
              simp [transition, hget 5 (by simp)])
        exact ⟨_, _, s0.join (s1.join (s2.join (s3.join (s4.join s5))))⟩
      | true :: true :: true :: b :: true :: false :: r, hy, hlen, hle, _, _ =>
        have hstep := parse_block_step M p (pre := pre) (b := b) (rem := r) (S := S)
          (by simpa [xBitEnc, List.append_assoc] using hy) (by simp at hle; omega)
        obtain ⟨ip', ws', hrest⟩ := ih (pre ++ [b]) r
          (by simpa [xBitEnc, List.map_append, List.flatten_append, List.append_assoc] using hy)
          (by simp at hlen; omega) (by simp at hle ⊢; omega)
        refine ⟨ip', ws', hstep.join ?_⟩
        convert hrest using 2
        apply Fin.ext; simp [mkIp, xBitEnc]
  have hy0 : y = (([] : List Bool).map xBitEnc).flatten ++ y := rfl
  obtain ⟨ip, ws, hreach⟩ := haux y.length [] y hy0 le_rfl (by simp; omega)
  refine ⟨ip, ws, ?_⟩
  rw [initCfg_eq_view]
  exact hreach

theorem copyK_and_rewind {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x rest : List Bool} {S : ℕ}
    (hy : y = delimit (bitEncode x) ++ rest) (hS : y.length + 2 ≤ S) :
    ∃ ip, ReachesInWindow M p S
      (view (some (.copyK false))
        (mkIp y (delimit (bitEncode x)).length (by rw [hy, List.length_append]; omega))
        (parseWorkState M.tm p.natDegree x) [])
      (view (some (.evalTerm ⟨0, Nat.zero_lt_succ _⟩)) ip
        (afterParseWS M.tm p.natDegree x (normalizeNat rest)) []) := by
  have hxlen : x.length ≤ y.length := by
    rw [hy, List.length_append, delimit_bitEncode_listBool, List.length_append,
      length_flatten_xBitEnc]
    omega
  have hwCopy : ∀ (kL : List Bool) (kp : ℤ), -(S : ℤ) ≤ kp → kp ≤ S →
      HeadsInWindow S
        { parseWorkState M.tm p.natDegree x with kTape := listTape kL, kPos := kp } := by
    intro kL kp h1 h2
    simp only [HeadsInWindow, window, Finset.mem_Icc, parseWorkState, initWorkState]
    exact ⟨⟨by omega, by omega⟩, ⟨h1, h2⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  have hwAfter : ∀ (kL : List Bool) (xp : ℤ), -(S : ℤ) ≤ xp → xp ≤ S →
      HeadsInWindow S
        { afterParseWS M.tm p.natDegree x kL with xPos := xp, ctrPos := fun _ => xp } := by
    intro kL xp h1 h2
    simp only [HeadsInWindow, window, Finset.mem_Icc, afterParseWS, initWorkState]
    exact ⟨⟨h1, h2⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      fun _ => ⟨h1, h2⟩, fun _ => ⟨by omega, by omega⟩⟩
  have hcopy : ∀ (pre_y kPre rem : List Bool) (lastF : Bool) (hy' : y = pre_y ++ rem),
      kPre.length + rem.length + 1 ≤ S →
      (∀ (h : kPre ≠ []), lastF = decide (kPre.getLast h = false)) →
      (kPre = [] → lastF = false) →
      ReachesInWindow M p S
        (view (some (.copyK lastF)) (mkIp y pre_y.length (by rw [hy', List.length_append]; omega))
          { parseWorkState M.tm p.natDegree x with
            kTape := listTape kPre
            kPos := kPre.length } [])
        (view (some .rewindK) (mkIp y y.length le_rfl)
          { parseWorkState M.tm p.natDegree x with
            kTape := listTape (normalizeNat (kPre ++ rem))
            kPos := (normalizeNat (kPre ++ rem)).length - 1 } []) := by
    intro pre_y kPre rem
    induction rem generalizing pre_y kPre with
    | nil =>
      intro lastF hy' hlen hne hnil
      have hpy : pre_y.length = y.length := by simp [hy']
      have hipEq : mkIp y pre_y.length (by rw [hy', List.length_append]; omega) =
          mkIp y y.length le_rfl := by apply Fin.ext; simp [mkIp, hpy]
      have hw0 := hwCopy kPre kPre.length (by omega) (by omega)
      cases hlf : lastF with
      | true =>
        have hk_ne : kPre ≠ [] := fun h => by rw [hnil h] at hlf; cases hlf
        have hlast : kPre.getLast? = some false := by
          rw [List.getLast?_eq_some_getLast hk_ne]
          have := hne hk_ne; rw [hlf] at this
          rw [of_decide_eq_true this.symm]
        have hnorm : normalizeNat (kPre ++ []) = kPre ++ [true] := by simp [normalizeNat, hlast]
        have hw1 := hwCopy (normalizeNat (kPre ++ []))
          ((normalizeNat (kPre ++ [])).length - 1) (by rw [hnorm]; simp)
          (by rw [hnorm]; simp; omega)
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view, hipEq, inputSymbol_mkIp_end]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp) ?_ ?_ rfl (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
        · rw [hnorm]; exact listTape_update_append kPre true
        · rw [hnorm]; simp
      | false =>
        have hlast : kPre.getLast? ≠ some false := by
          cases kPre with
          | nil => simp
          | cons b t =>
            have hk_ne : b :: t ≠ [] := List.cons_ne_nil _ _
            rw [List.getLast?_eq_some_getLast hk_ne]
            have := hne hk_ne; rw [hlf] at this
            intro heq
            have hb : (b :: t).getLast hk_ne = false := Option.some.inj heq
            simp [hb] at this
        have hnorm : normalizeNat kPre = kPre := by simp [normalizeNat, hlast]
        have hw1 := hwCopy (normalizeNat (kPre ++ []))
          ((normalizeNat (kPre ++ [])).length - 1) (by simp [hnorm]; omega) (by simp [hnorm]; omega)
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view, hipEq, inputSymbol_mkIp_end]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp) (by simp [writeCell, hnorm]) (by simp [hnorm]; omega)
          rfl (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | cons b t ih =>
      intro lastF hy' hlen hne hnil
      have hw0 := hwCopy kPre kPre.length (by omega) (by simp at hlen; omega)
      have hw1 := hwCopy (kPre ++ [b]) (kPre ++ [b]).length (by simp; omega)
        (by simp at hlen ⊢; omega)
      have hlt : pre_y.length < y.length := by rw [hy', List.length_append]; simp
      have hgb : y[pre_y.length]'hlt = b := by
        simp [hy']
      have hy'' : y = (pre_y ++ [b]) ++ t := by simpa [List.append_assoc] using hy'
      have s0 : ReachesInWindow M p S
          (view (some (.copyK lastF)) (mkIp y pre_y.length hlt.le)
            { parseWorkState M.tm p.natDegree x with
              kTape := listTape kPre, kPos := kPre.length } [])
          (view (some (.copyK (!b))) (mkIp y (pre_y.length + 1) hlt)
            { parseWorkState M.tm p.natDegree x with
              kTape := listTape (kPre ++ [b]), kPos := (kPre ++ [b]).length } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view, inputSymbol_mkIp_lt hlt, hgb]
        exact command_apply_view (moveInputPos_mkIp hlt)
          rfl (by simp) (listTape_update_append kPre b) (by simp)
          rfl (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      have s1 := ih (pre_y ++ [b]) (kPre ++ [b]) (!b) hy'' (by simp at hlen ⊢; omega)
        (fun h => by cases b <;> simp) (fun h => by simp at h)
      have s1' : ReachesInWindow M p S
          (view (some (.copyK (!b))) (mkIp y (pre_y.length + 1) hlt)
            { parseWorkState M.tm p.natDegree x with
              kTape := listTape (kPre ++ [b]), kPos := (kPre ++ [b]).length } [])
          (view (some .rewindK) (mkIp y y.length le_rfl)
            { parseWorkState M.tm p.natDegree x with
              kTape := listTape (normalizeNat (kPre ++ b :: t)),
              kPos := (normalizeNat (kPre ++ b :: t)).length - 1 } []) := by
        have hcons : kPre ++ [b] ++ t = kPre ++ b :: t := by simp
        rw [hcons] at s1
        convert s1 using 2
        apply Fin.ext; simp [mkIp]
      exact s0.join s1'
  have h1 := hcopy (delimit (bitEncode x)) [] rest false hy
    (by rw [hy, List.length_append] at hS; simp; omega) (fun h => absurd rfl h) (fun _ => rfl)
  simp only [List.nil_append] at h1
  let kBits := normalizeNat rest
  have hklen : kBits.length ≤ y.length + 1 := by
    have := length_normalizeNat_le rest
    have hrlen : rest.length ≤ y.length := by rw [hy, List.length_append]; omega
    exact this.trans (by omega)
  let ipEnd := mkIp y y.length le_rfl
  have hrewK : ∀ (pos : ℕ), pos ≤ kBits.length →
      ReachesInWindow M p S
        (view (some .rewindK) ipEnd
          { parseWorkState M.tm p.natDegree x with
            kTape := listTape kBits, kPos := (pos : ℤ) - 1 } [])
        (view (some .rewindX) ipEnd
          { afterParseWS M.tm p.natDegree x kBits with
            xPos := (x.length : ℤ) - 1, ctrPos := fun _ => (x.length : ℤ) - 1 } []) := by
    intro pos
    induction pos with
    | zero =>
      intro _
      have hw0 := hwCopy kBits ((0 : ℤ) - 1) (by omega) (by omega)
      have hw1 := hwAfter kBits ((x.length : ℤ) - 1) (by omega) (by omega)
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      have hrk : listTape kBits ((0 : ℤ) - 1) = none := by simpa using listTape_at_neg_one kBits
      simp only [transition, tapeFn_apply_tK, hrk]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp [parseWorkState]; omega)
        rfl (by simp [afterParseWS, initWorkState])
        rfl (by simp [parseWorkState, afterParseWS])
        rfl (by simp [parseWorkState, afterParseWS])
        (fun _ => rfl) (fun _ => by simp [parseWorkState]; omega)
        (fun _ _ => rfl) (fun _ _ => by simp [parseWorkState, afterParseWS])
    | succ pos ih =>
      intro hle
      have hw0 := hwCopy kBits (((pos + 1 : ℕ) : ℤ) - 1) (by omega) (by omega)
      have hw1 := hwCopy kBits ((pos : ℤ) - 1) (by omega) (by omega)
      have s0 : ReachesInWindow M p S
          (view (some .rewindK) ipEnd
            { parseWorkState M.tm p.natDegree x with
              kTape := listTape kBits, kPos := ((pos + 1 : ℕ) : ℤ) - 1 } [])
          (view (some .rewindK) ipEnd
            { parseWorkState M.tm p.natDegree x with
              kTape := listTape kBits, kPos := (pos : ℤ) - 1 } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrk : listTape kBits (((pos + 1 : ℕ) : ℤ) - 1) = some (kBits[pos]'(by omega)) := by
          have : (((pos + 1 : ℕ) : ℤ) - 1) = (pos : ℤ) := by omega
          rw [this, listTape_at_nat, List.getElem?_eq_getElem (by omega)]
        simp only [transition, tapeFn_apply_tK, hrk]
        exact command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp; omega) rfl (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      exact s0.join (ih (by omega))
  have hrewX : ∀ (pos : ℕ), pos ≤ x.length →
      ReachesInWindow M p S
        (view (some .rewindX) ipEnd
          { afterParseWS M.tm p.natDegree x kBits with
            xPos := (pos : ℤ) - 1, ctrPos := fun _ => (pos : ℤ) - 1 } [])
        (view (some (.evalTerm ⟨0, Nat.zero_lt_succ _⟩)) ipEnd
          (afterParseWS M.tm p.natDegree x kBits) []) := by
    intro pos
    induction pos with
    | zero =>
      intro _
      have hw0 := hwAfter kBits ((0 : ℤ) - 1) (by omega) (by omega)
      have hw1 := hwAfter kBits 0 (by omega) (by omega)
      have hw1' : HeadsInWindow S (afterParseWS M.tm p.natDegree x kBits) := hw1
      apply ReachesInWindow.single _ hw0 hw1'
      rw [step_view]
      have hrx : (afterParseWS M.tm p.natDegree x kBits).xTape ((0 : ℤ) - 1) = none := by
        simpa [afterParseWS] using listTape_at_neg_one x
      simp only [transition, tapeFn_apply_tX, hrx]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp [afterParseWS, initWorkState]) rfl (by simp) rfl (by simp) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp [afterParseWS, initWorkState])
        (fun _ _ => rfl) (fun _ _ => by simp)
    | succ pos ih =>
      intro hle
      have hw0 := hwAfter kBits (((pos + 1 : ℕ) : ℤ) - 1) (by omega) (by omega)
      have hw1 := hwAfter kBits ((pos : ℤ) - 1) (by omega) (by omega)
      have s0 : ReachesInWindow M p S
          (view (some .rewindX) ipEnd
            { afterParseWS M.tm p.natDegree x kBits with
              xPos := ((pos + 1 : ℕ) : ℤ) - 1, ctrPos := fun _ => ((pos + 1 : ℕ) : ℤ) - 1 } [])
          (view (some .rewindX) ipEnd
            { afterParseWS M.tm p.natDegree x kBits with
              xPos := (pos : ℤ) - 1, ctrPos := fun _ => (pos : ℤ) - 1 } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrx : (afterParseWS M.tm p.natDegree x kBits).xTape (((pos + 1 : ℕ) : ℤ) - 1) =
            some (x[pos]'(by omega)) := by
          have : (((pos + 1 : ℕ) : ℤ) - 1) = (pos : ℤ) := by omega
          rw [this]; exact (listTape_at_nat x pos).trans (List.getElem?_eq_getElem (by omega))
        simp only [transition, tapeFn_apply_tX, hrx]
        exact command_apply_view (moveInputPos_zero _)
          rfl (by simp; omega) rfl (by simp) rfl (by simp) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp; omega) (fun _ _ => rfl) (fun _ _ => by simp)
      exact s0.join (ih (by omega))
  exact ⟨ipEnd, h1.join ((hrewK kBits.length le_rfl).join (hrewX x.length le_rfl))⟩

-- Section 6: Phase 2 (Evaluating `p(|x|)` onto the witness tape)

theorem eval_poly_run {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime bitEncode bitEncode R) (p : Polynomial ℕ)
    {y x kBits : List Bool} {S : ℕ} (ip : Fin (y.length + 2))
    (hxS : x.length + 1 ≤ S) (hmS : p.eval x.length + 1 ≤ S) :
    ReachesInWindow M p S
      (view (some (.evalTerm ⟨0, Nat.zero_lt_succ _⟩)) ip
        (afterParseWS M.tm p.natDegree x kBits) [])
      (view (some .loadWSeek) ip
        { afterParseWS M.tm p.natDegree x kBits with
          wTape := listTape (List.replicate (p.eval x.length) false) } []) := by
  let base := afterParseWS M.tm p.natDegree x kBits
  have hwBase : ∀ (wL : List Bool) (wP : ℤ) (cp : Fin p.natDegree → ℤ),
      -(S : ℤ) ≤ wP → wP ≤ S → (∀ j, -(S : ℤ) ≤ cp j ∧ cp j ≤ S) →
      HeadsInWindow S { base with wTape := listTape wL, wPos := wP, ctrPos := cp } := by
    intro wL wP cp hw1 hw2 hcp
    simp only [HeadsInWindow, base, afterParseWS, initWorkState]
    exact ⟨mem_window_of_bounds (by omega) (by omega),
      mem_window_of_bounds (by omega) (by omega),
      mem_window_of_bounds hw1 hw2,
      mem_window_of_bounds (by omega) (by omega),
      fun j => mem_window_of_bounds (hcp j).1 (hcp j).2,
      fun _ => mem_window_of_bounds (by omega) (by omega)⟩
  -- Helper: rewind a single counter `j` from `pos - 1` down to `-1` and exit `evalRewind i j`.
  have hrewCtr : ∀ (i : Fin (polyDegrees p).length) (j : Fin p.natDegree)
      (wL : List Bool) (cp : Fin p.natDegree → ℤ) (pos : ℕ),
      wL.length ≤ S → pos ≤ x.length →
      (∀ j', j' ≠ j → -(S : ℤ) ≤ cp j' ∧ cp j' ≤ S) →
      (∀ j', j' ≠ j → cp j' + 1 ≤ S) →
      let deg := (polyDegrees p)[i.val]'i.isLt
      ReachesInWindow M p S
        (view (some (.evalRewind i j)) ip
          { base with
            wTape := listTape wL
            wPos := wL.length
            ctrPos := Function.update cp j ((pos : ℤ) - 1) } [])
        (if hlt : j.val + 1 < deg.val then
          let jnext : Fin p.natDegree := ⟨j.val + 1, by have := deg.isLt; omega⟩
          view (some (.evalCheck i jnext)) ip
            { base with
              wTape := listTape wL
              wPos := wL.length
              ctrPos := Function.update (Function.update cp j 0) jnext (cp jnext + 1) } []
        else
          view (some (.evalTerm ⟨i.val + 1, by have := i.isLt; omega⟩)) ip
            { base with
              wTape := listTape wL
              wPos := wL.length
              ctrPos := Function.update cp j 0 } []) := by
    intro i j wL cp pos hwL hpos hcp hcp1
    induction pos with
    | zero =>
      dsimp only
      have hw0 : HeadsInWindow S { base with
  wTape := listTape wL, wPos := wL.length,
          ctrPos := Function.update cp j ((0 : ℤ) - 1) } :=
        hwBase wL wL.length _ (by omega) (by omega) (fun j' => by
          by_cases h : j' = j
          · subst h; simp; omega
          · rw [Function.update_of_ne h]; exact hcp j' h)
      have hrc : base.ctrTape j (Function.update cp j ((0 : ℤ) - 1) j) = none := by
        simp [base, afterParseWS, listTape_at_neg_one]
      split_ifs with hlt
      · let jnext : Fin p.natDegree :=
          ⟨j.val + 1, by have := ((polyDegrees p)[i.val]'i.isLt).isLt; omega⟩
        have hjne : jnext ≠ j := by intro h; have := congrArg Fin.val h; simp [jnext] at this
        have hw1 : HeadsInWindow S { base with
  wTape := listTape wL, wPos := wL.length,
            ctrPos := Function.update (Function.update cp j 0) jnext (cp jnext + 1) } :=
          hwBase wL wL.length _ (by omega) (by omega) (fun j' => by
            by_cases h1 : j' = jnext
            · subst h1; simp; have := hcp jnext hjne; have := hcp1 jnext hjne; omega
            · rw [Function.update_of_ne h1]
              by_cases h2 : j' = j
              · subst h2; simp
              · rw [Function.update_of_ne h2]; exact hcp j' h2)
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        simp only [transition, tapeFn_apply_tCtr, hrc, hlt, ↓reduceDIte]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
          (fun _ => by split_ifs <;> rfl) (fun j' => ?_) (fun _ _ => rfl) (fun _ _ => by simp)
        by_cases h1 : j' = jnext
        · subst h1
          simp [hjne, jnext]
        · by_cases h2 : j' = j
          · subst h2
            simp [Function.update_of_ne (Ne.symm hjne)]
          · have h1' : j' ≠
                ⟨j.val + 1, by have := ((polyDegrees p)[i.val]'i.isLt).isLt; omega⟩ := h1
            simp [h1, h2, h1']
      · have hw1 : HeadsInWindow S { base with
  wTape := listTape wL, wPos := wL.length,
            ctrPos := Function.update cp j 0 } :=
          hwBase wL wL.length _ (by omega) (by omega) (fun j' => by
            by_cases h : j' = j
            · subst h; simp
            · rw [Function.update_of_ne h]; exact hcp j' h)
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        simp only [transition, tapeFn_apply_tCtr, hrc, hlt, ↓reduceDIte]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
          (fun _ => by split_ifs <;> rfl) (fun j' => ?_) (fun _ _ => rfl) (fun _ _ => by simp)
        by_cases h : j' = j
        · subst h; simp
        · simp [h]
    | succ pos ih =>
      dsimp only
      have hw0 : HeadsInWindow S { base with
  wTape := listTape wL, wPos := wL.length,
          ctrPos := Function.update cp j (((pos + 1 : ℕ) : ℤ) - 1) } :=
        hwBase wL wL.length _ (by omega) (by omega) (fun j' => by
          by_cases h : j' = j
          · subst h; simp; omega
          · rw [Function.update_of_ne h]; exact hcp j' h)
      have hw1 : HeadsInWindow S { base with
  wTape := listTape wL, wPos := wL.length,
          ctrPos := Function.update cp j ((pos : ℤ) - 1) } :=
        hwBase wL wL.length _ (by omega) (by omega) (fun j' => by
          by_cases h : j' = j
          · subst h; simp; omega
          · rw [Function.update_of_ne h]; exact hcp j' h)
      have s0 : ReachesInWindow M p S
          (view (some (.evalRewind i j)) ip
            { base with
  wTape := listTape wL, wPos := wL.length,
              ctrPos := Function.update cp j (((pos + 1 : ℕ) : ℤ) - 1) } [])
          (view (some (.evalRewind i j)) ip
            { base with
  wTape := listTape wL, wPos := wL.length,
              ctrPos := Function.update cp j ((pos : ℤ) - 1) } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrc : base.ctrTape j (Function.update cp j (((pos + 1 : ℕ) : ℤ) - 1) j) =
            some true := by
          simp only [Function.update_self, base, afterParseWS]
          have : (((pos + 1 : ℕ) : ℤ) - 1) = (pos : ℤ) := by omega
          rw [this, listTape_at_nat, List.getElem?_eq_getElem (by simp; omega),
            List.getElem_replicate]
        simp only [transition, tapeFn_apply_tCtr, hrc]
        refine command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
          (fun _ => by split_ifs <;> rfl) (fun j' => ?_) (fun _ _ => rfl) (fun _ _ => by simp)
        by_cases h : j' = j
        · subst h; simp; omega
        · simp [h]
      exact s0.join (ih (by omega))
  -- Nested loop over counters `0 .. j` for term `i`:
  have hcheck : ∀ (jVal : ℕ) (hj : jVal < p.natDegree) (i : Fin (polyDegrees p).length),
      jVal < ((polyDegrees p)[i.val]'i.isLt).val →
      ∀ (r : ℕ) (wL : List Bool) (cp : Fin p.natDegree → ℤ),
      r ≤ x.length →
      wL.length + (x.length - r) * x.length ^ jVal ≤ S →
      (∀ j' : Fin p.natDegree, j'.val < jVal → cp j' = 0) →
      cp ⟨jVal, hj⟩ = r →
      (∀ j' : Fin p.natDegree, jVal < j'.val → 0 ≤ cp j' ∧ cp j' ≤ x.length) →
      let deg := (polyDegrees p)[i.val]'i.isLt
      let wL' := wL ++ List.replicate ((x.length - r) * x.length ^ jVal) false
      ReachesInWindow M p S
        (view (some (.evalCheck i ⟨jVal, hj⟩)) ip
          { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } [])
        (if hlt : jVal + 1 < deg.val then
          let jnext : Fin p.natDegree := ⟨jVal + 1, by have := deg.isLt; omega⟩
          view (some (.evalCheck i jnext)) ip
            { base with
  wTape := listTape wL', wPos := wL'.length,
              ctrPos := Function.update (Function.update cp ⟨jVal, hj⟩ 0) jnext (cp jnext + 1) } []
        else
          view (some (.evalTerm ⟨i.val + 1, by have := i.isLt; omega⟩)) ip
            { base with
  wTape := listTape wL', wPos := wL'.length,
              ctrPos := Function.update cp ⟨jVal, hj⟩ 0 } []) := by
    intro jVal
    induction jVal with
    | zero =>
      intro hj i hdeg r
      have hinner : ∀ (rem : ℕ) (r : ℕ) (wL : List Bool) (cp : Fin p.natDegree → ℤ),
          x.length - r = rem → r ≤ x.length →
          wL.length + (x.length - r) * x.length ^ 0 ≤ S →
          cp ⟨0, hj⟩ = r →
          (∀ j' : Fin p.natDegree, 0 < j'.val → 0 ≤ cp j' ∧ cp j' ≤ x.length) →
          let deg := (polyDegrees p)[i.val]'i.isLt
          let wL' := wL ++ List.replicate ((x.length - r) * x.length ^ 0) false
          ReachesInWindow M p S
            (view (some (.evalCheck i ⟨0, hj⟩)) ip
              { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } [])
            (if hlt : 0 + 1 < deg.val then
              let jnext : Fin p.natDegree := ⟨0 + 1, by have := deg.isLt; omega⟩
              view (some (.evalCheck i jnext)) ip
                { base with
  wTape := listTape wL', wPos := wL'.length,
                  ctrPos := Function.update (Function.update cp ⟨0, hj⟩ 0) jnext (cp jnext + 1) } []
            else
              view (some (.evalTerm ⟨i.val + 1, by have := i.isLt; omega⟩)) ip
                { base with
  wTape := listTape wL', wPos := wL'.length,
                  ctrPos := Function.update cp ⟨0, hj⟩ 0 } []) := by
        intro rem
        induction rem with
        | zero =>
          intro r wL cp hrem hr hwL hcp0 hcpHi
          have hrx : r = x.length := by omega
          subst hrx
          dsimp only
          have hw0 : HeadsInWindow S
              { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } :=
            hwBase wL wL.length cp (by simp at hwL; omega) (by simp at hwL; omega) (fun j' => by
              by_cases h0 : j' = ⟨0, hj⟩
              · subst h0; rw [hcp0]; omega
              · have hgt : 0 < j'.val := by
                  have : j'.val ≠ 0 := fun hz => h0 (Fin.ext hz)
                  omega
                have := hcpHi j' hgt; omega)
          have hw1 : HeadsInWindow S
              { base with
  wTape := listTape wL, wPos := wL.length,
                ctrPos := Function.update cp ⟨0, hj⟩ ((x.length : ℤ) - 1) } :=
            hwBase wL wL.length _ (by simp at hwL; omega) (by simp at hwL; omega) (fun j' => by
              by_cases h0 : j' = ⟨0, hj⟩
              · subst h0; simp; omega
              · rw [Function.update_of_ne h0]
                have hgt : 0 < j'.val := by
                  have : j'.val ≠ 0 := fun hz => h0 (Fin.ext hz)
                  omega
                have := hcpHi j' hgt; omega)
          have s0 : ReachesInWindow M p S
              (view (some (.evalCheck i ⟨0, hj⟩)) ip
                { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } [])
              (view (some (.evalRewind i ⟨0, hj⟩)) ip
                { base with
  wTape := listTape wL, wPos := wL.length,
                  ctrPos := Function.update cp ⟨0, hj⟩ ((x.length : ℤ) - 1) } []) := by
            apply ReachesInWindow.single _ hw0 hw1
            rw [step_view]
            have hrc : base.ctrTape ⟨0, hj⟩ (cp ⟨0, hj⟩) = none := by
              simp only [base, afterParseWS, hcp0, listTape_at_nat]
              exact List.getElem?_eq_none (by simp)
            simp only [transition, tapeFn_apply_tCtr, hrc]
            refine command_apply_view (moveInputPos_zero _)
              rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
              (fun _ => by split_ifs <;> rfl) (fun j' => ?_) (fun _ _ => rfl) (fun _ _ => by simp)
            by_cases h0 : j' = ⟨0, hj⟩
            · subst h0; simp [hcp0]; omega
            · simp [h0]
          have s1 := hrewCtr i ⟨0, hj⟩ wL cp x.length (by simp at hwL; omega) le_rfl
            (fun j' hne => by
              have hgt : 0 < j'.val := by
                have : j'.val ≠ 0 := fun hz => hne (Fin.ext hz)
                omega
              have := hcpHi j' hgt; omega)
            (fun j' hne => by
              have hgt : 0 < j'.val := by
                have : j'.val ≠ 0 := fun hz => hne (Fin.ext hz)
                omega
              have := hcpHi j' hgt; omega)
          simpa using s0.join s1
        | succ rem ihRem =>
          intro r wL cp hrem hr hwL hcp0 hcpHi
          dsimp only
          have hrlt : r < x.length := by omega
          have hw0 : HeadsInWindow S
              { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } :=
            hwBase wL wL.length cp (by omega) (by omega) (fun j' => by
              by_cases h0 : j' = ⟨0, hj⟩
              · subst h0; rw [hcp0]; omega
              · have hgt : 0 < j'.val := by
                  have : j'.val ≠ 0 := fun hz => h0 (Fin.ext hz)
                  omega
                have := hcpHi j' hgt; omega)
          have hw1 : HeadsInWindow S
              { base with
  wTape := listTape (wL ++ [false]), wPos := (wL ++ [false]).length,
                ctrPos := Function.update cp ⟨0, hj⟩ ((r + 1 : ℕ) : ℤ) } :=
            hwBase (wL ++ [false]) (wL ++ [false]).length _ (by simp; omega)
              (by simp at hwL ⊢; omega) (fun j' => by
              by_cases h0 : j' = ⟨0, hj⟩
              · subst h0; simp; omega
              · rw [Function.update_of_ne h0]
                have hgt : 0 < j'.val := by
                  have : j'.val ≠ 0 := fun hz => h0 (Fin.ext hz)
                  omega
                have := hcpHi j' hgt; omega)
          have s0 : ReachesInWindow M p S
              (view (some (.evalCheck i ⟨0, hj⟩)) ip
                { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } [])
              (view (some (.evalCheck i ⟨0, hj⟩)) ip
                { base with
  wTape := listTape (wL ++ [false]), wPos := (wL ++ [false]).length,
                  ctrPos := Function.update cp ⟨0, hj⟩ ((r + 1 : ℕ) : ℤ) } []) := by
            apply ReachesInWindow.single _ hw0 hw1
            rw [step_view]
            have hrc : base.ctrTape ⟨0, hj⟩ (cp ⟨0, hj⟩) = some true := by
              simp only [base, afterParseWS, hcp0, listTape_at_nat]
              rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
            simp only [transition, tapeFn_apply_tCtr, hrc, ↓reduceDIte]
            refine command_apply_view (moveInputPos_zero _)
              rfl (by simp) rfl (by simp) (listTape_update_append wL false) (by simp)
              rfl (by simp) (fun _ => by split_ifs <;> rfl) (fun j' => ?_)
              (fun _ _ => rfl) (fun _ _ => by simp)
            by_cases h0 : j' = ⟨0, hj⟩
            · subst h0; simp [hcp0]
            · simp [h0]
          have s1 := ihRem (r + 1) (wL ++ [false]) (Function.update cp ⟨0, hj⟩ ((r + 1 : ℕ) : ℤ))
            (by omega) (by omega) (by simp at hwL ⊢; omega) (by simp)
            (fun j' hgt => by
              have hne : j' ≠ ⟨0, hj⟩ := fun h => by subst h; simp at hgt
              rw [Function.update_of_ne hne]; exact hcpHi j' hgt)
          have hupd : Function.update (Function.update cp ⟨0, hj⟩ ((r + 1 : ℕ) : ℤ)) ⟨0, hj⟩ 0 =
              Function.update cp ⟨0, hj⟩ 0 := Function.update_idem ..
          have hwlEq : (wL ++ [false]) ++
                List.replicate ((x.length - (r + 1)) * x.length ^ 0) false =
              wL ++ List.replicate ((x.length - r) * x.length ^ 0) false := by
            simp only [pow_zero, mul_one, List.append_assoc, List.singleton_append]
            congr 1
            rw [show x.length - r = (x.length - (r + 1)) + 1 by omega, List.replicate_succ]
          have hcpNext : ∀ (jnext : Fin p.natDegree), jnext.val = 1 →
              Function.update cp ⟨0, hj⟩ ((r + 1 : ℕ) : ℤ) jnext = cp jnext := by
            intro jnext hjn
            exact Function.update_of_ne (fun h => by subst h; simp at hjn) _ _
          have s1' := s1
          simp only [hupd, hwlEq] at s1'
          split_ifs at s1' ⊢ with hlt
          · rw [hcpNext ⟨0 + 1, by have := ((polyDegrees p)[i.val]'i.isLt).isLt; omega⟩ rfl] at s1'
            exact s0.join s1'
          · exact s0.join s1'
      intro wL cp hr hwL _ hcp0 hcpHi
      exact hinner (x.length - r) r wL cp rfl hr hwL hcp0 hcpHi
    | succ jVal ihJ =>
      intro hj i hdeg r
      have hinner : ∀ (rem : ℕ) (r : ℕ) (wL : List Bool) (cp : Fin p.natDegree → ℤ),
          x.length - r = rem → r ≤ x.length →
          wL.length + (x.length - r) * x.length ^ (jVal + 1) ≤ S →
          (∀ j' : Fin p.natDegree, j'.val < jVal + 1 → cp j' = 0) →
          cp ⟨jVal + 1, hj⟩ = r →
          (∀ j' : Fin p.natDegree, jVal + 1 < j'.val → 0 ≤ cp j' ∧ cp j' ≤ x.length) →
          let deg := (polyDegrees p)[i.val]'i.isLt
          let wL' := wL ++ List.replicate ((x.length - r) * x.length ^ (jVal + 1)) false
          ReachesInWindow M p S
            (view (some (.evalCheck i ⟨jVal + 1, hj⟩)) ip
              { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } [])
            (if hlt : jVal + 1 + 1 < deg.val then
              let jnext : Fin p.natDegree := ⟨jVal + 1 + 1, by have := deg.isLt; omega⟩
              view (some (.evalCheck i jnext)) ip
                { base with
  wTape := listTape wL', wPos := wL'.length,
                  ctrPos := Function.update (Function.update cp ⟨jVal + 1, hj⟩ 0) jnext
                    (cp jnext + 1) } []
            else
              view (some (.evalTerm ⟨i.val + 1, by have := i.isLt; omega⟩)) ip
                { base with
  wTape := listTape wL', wPos := wL'.length,
                  ctrPos := Function.update cp ⟨jVal + 1, hj⟩ 0 } []) := by
        intro rem
        induction rem with
        | zero =>
          intro r wL cp hrem hr hwL hcpLo hcpCur hcpHi
          have hrx : r = x.length := by omega
          subst hrx
          dsimp only
          have hcpBnd : ∀ j' : Fin p.natDegree, -(S : ℤ) ≤ cp j' ∧ cp j' ≤ S := by
            intro j'
            rcases lt_trichotomy j'.val (jVal + 1) with hlt | heq | hgt
            · rw [hcpLo j' hlt]; omega
            · have : j' = ⟨jVal + 1, hj⟩ := Fin.ext heq
              subst this; rw [hcpCur]; omega
            · have := hcpHi j' hgt; omega
          have hw0 : HeadsInWindow S
              { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } :=
            hwBase wL wL.length cp (by simp at hwL; omega) (by simp at hwL; omega) hcpBnd
          have hw1 : HeadsInWindow S
              { base with
  wTape := listTape wL, wPos := wL.length,
                ctrPos := Function.update cp ⟨jVal + 1, hj⟩ ((x.length : ℤ) - 1) } :=
            hwBase wL wL.length _ (by simp at hwL; omega) (by simp at hwL; omega) (fun j' => by
              by_cases h0 : j' = ⟨jVal + 1, hj⟩
              · subst h0; simp; omega
              · rw [Function.update_of_ne h0]; exact hcpBnd j')
          have s0 : ReachesInWindow M p S
              (view (some (.evalCheck i ⟨jVal + 1, hj⟩)) ip
                { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } [])
              (view (some (.evalRewind i ⟨jVal + 1, hj⟩)) ip
                { base with
  wTape := listTape wL, wPos := wL.length,
                  ctrPos := Function.update cp ⟨jVal + 1, hj⟩ ((x.length : ℤ) - 1) } []) := by
            apply ReachesInWindow.single _ hw0 hw1
            rw [step_view]
            have hrc : base.ctrTape ⟨jVal + 1, hj⟩ (cp ⟨jVal + 1, hj⟩) = none := by
              simp only [base, afterParseWS, hcpCur, listTape_at_nat]
              exact List.getElem?_eq_none (by simp)
            simp only [transition, tapeFn_apply_tCtr, hrc]
            refine command_apply_view (moveInputPos_zero _)
              rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
              (fun _ => by split_ifs <;> rfl) (fun j' => ?_) (fun _ _ => rfl) (fun _ _ => by simp)
            by_cases h0 : j' = ⟨jVal + 1, hj⟩
            · subst h0; simp [hcpCur]; omega
            · simp [h0]
          have s1 := hrewCtr i ⟨jVal + 1, hj⟩ wL cp x.length (by simp at hwL; omega) le_rfl
            (fun j' _ => hcpBnd j')
            (fun j' hne => by
              rcases lt_trichotomy j'.val (jVal + 1) with hlt | heq | hgt
              · rw [hcpLo j' hlt]; omega
              · exact absurd (Fin.ext heq) hne
              · have := hcpHi j' hgt; omega)
          simpa using s0.join s1
        | succ rem ihRem =>
          intro r wL cp hrem hr hwL hcpLo hcpCur hcpHi
          dsimp only
          have hrlt : r < x.length := by omega
          have hcpBnd : ∀ j' : Fin p.natDegree, -(S : ℤ) ≤ cp j' ∧ cp j' ≤ S := by
            intro j'
            rcases lt_trichotomy j'.val (jVal + 1) with hlt | heq | hgt
            · rw [hcpLo j' hlt]; omega
            · have : j' = ⟨jVal + 1, hj⟩ := Fin.ext heq
              subst this; rw [hcpCur]; omega
            · have := hcpHi j' hgt; omega
          have hw0 : HeadsInWindow S
              { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } :=
            hwBase wL wL.length cp (by omega) (by omega) hcpBnd
          have s0 : ReachesInWindow M p S
              (view (some (.evalCheck i ⟨jVal + 1, hj⟩)) ip
                { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } [])
              (view (some (.evalCheck i ⟨jVal, by omega⟩)) ip
                { base with
  wTape := listTape wL, wPos := wL.length, ctrPos := cp } []) := by
            apply ReachesInWindow.single _ hw0 hw0
            rw [step_view]
            have hrc : base.ctrTape ⟨jVal + 1, hj⟩ (cp ⟨jVal + 1, hj⟩) = some true := by
              simp only [base, afterParseWS, hcpCur, listTape_at_nat]
              rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
            simp only [transition, tapeFn_apply_tCtr, hrc, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceDIte, Nat.add_sub_cancel]
            exact command_apply_view (moveInputPos_zero _)
              rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
              (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
          have hpowStep : (x.length - r) * x.length ^ (jVal + 1) =
              x.length * x.length ^ jVal + (x.length - (r + 1)) * x.length ^ (jVal + 1) := by
            have : x.length - r = 1 + (x.length - (r + 1)) := by omega
            rw [this, add_mul, one_mul, pow_succ']
          have s1 := ihJ (by omega) i (by omega) 0 wL cp (Nat.zero_le _)
            (by rw [Nat.sub_zero]; omega)
            (fun j' hlt => hcpLo j' (by omega))
            (by simpa using hcpLo ⟨jVal, by omega⟩ (by simp))
            (fun j' hgt => by
              rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hgt'
              · have : j' = ⟨jVal + 1, hj⟩ := Fin.ext heq.symm
                subst this; rw [hcpCur]; omega
              · exact hcpHi j' hgt')
          simp only [Nat.sub_zero, hdeg, ↓reduceDIte] at s1
          have hupdSelf : Function.update cp ⟨jVal, by omega⟩ 0 = cp :=
            Function.update_eq_self_iff.mpr (hcpLo ⟨jVal, by omega⟩ (by simp)).symm
          rw [hupdSelf, hcpCur] at s1
          let wL1 := wL ++ List.replicate (x.length * x.length ^ jVal) false
          let cp1 := Function.update cp ⟨jVal + 1, hj⟩ ((r + 1 : ℕ) : ℤ)
          have hcp1_eq : Function.update cp ⟨jVal + 1, hj⟩ ((r : ℤ) + 1) = cp1 := by
            simp [cp1]
          rw [hcp1_eq] at s1
          have s2 := ihRem (r + 1) wL1 cp1 (by omega) (by omega)
            (by simp only [wL1, List.length_append, List.length_replicate]; omega)
            (fun j' hlt => by
              have hne : j' ≠ ⟨jVal + 1, hj⟩ := fun h => by subst h; simp at hlt
              simp [cp1, Function.update_of_ne hne, hcpLo j' hlt])
            (by simp [cp1])
            (fun j' hgt => by
              have hne : j' ≠ ⟨jVal + 1, hj⟩ := fun h => by subst h; simp at hgt
              simp [cp1, Function.update_of_ne hne, hcpHi j' hgt])
          have hupdIdem : Function.update cp1 ⟨jVal + 1, hj⟩ 0 =
              Function.update cp ⟨jVal + 1, hj⟩ 0 := Function.update_idem ..
          have hwlEq : wL1 ++ List.replicate ((x.length - (r + 1)) * x.length ^ (jVal + 1)) false =
              wL ++ List.replicate ((x.length - r) * x.length ^ (jVal + 1)) false := by
            simp only [wL1, List.append_assoc, ← List.replicate_add, ← hpowStep]
          have hcpNext : ∀ (jnext : Fin p.natDegree), jnext.val = jVal + 2 →
              cp1 jnext = cp jnext := by
            intro jnext hjn
            exact Function.update_of_ne (fun h => by subst h; simp at hjn) _ _
          have s2' := s2
          simp only [hupdIdem, hwlEq] at s2'
          split_ifs at s2' ⊢ with hlt
          · rw [hcpNext ⟨jVal + 1 + 1, by have := ((polyDegrees p)[i.val]'i.isLt).isLt; omega⟩
              (by simp)] at s2'
            exact s0.join (s1.join s2')
          · exact s0.join (s1.join s2')
      intro wL cp hr hwL hcpLo hcpCur hcpHi
      exact hinner (x.length - r) r wL cp rfl hr hwL hcpLo hcpCur hcpHi
  -- Loop over all monomials `i` in `polyDegrees p`:
  have hterms : ∀ (rem : ℕ) (i : Fin ((polyDegrees p).length + 1)) (wL : List Bool),
      (polyDegrees p).length - i.val = rem →
      wL.length + (((polyDegrees p).drop i.val).map fun d => x.length ^ d.val).sum ≤ S →
      let wL' := wL ++ List.replicate
        (((polyDegrees p).drop i.val).map fun d => x.length ^ d.val).sum false
      ReachesInWindow M p S
        (view (some (.evalTerm i)) ip
          { base with wTape := listTape wL, wPos := wL.length } [])
        (view (some .rewindWInit) ip
          { base with wTape := listTape wL', wPos := (wL'.length : ℤ) - 1 } []) := by
    intro rem
    induction rem with
    | zero =>
      intro i wL hrem hwL
      have hi : i.val = (polyDegrees p).length := by have := i.isLt; omega
      have hdrop : (polyDegrees p).drop i.val = [] := by simp [hi]
      have hw0 : HeadsInWindow S { base with wTape := listTape wL, wPos := wL.length } :=
        hwBase wL wL.length _ (by simp [hdrop] at hwL; omega) (by simp [hdrop] at hwL; omega)
          (fun _ => by simp [base, afterParseWS, initWorkState])
      have hw1 : HeadsInWindow S
          { base with wTape := listTape wL, wPos := (wL.length : ℤ) - 1 } :=
        hwBase wL ((wL.length : ℤ) - 1) _ (by simp [hdrop] at hwL; omega)
          (by simp [hdrop] at hwL; omega)
          (fun _ => by simp [base, afterParseWS, initWorkState])
      simp only [hdrop, List.map_nil, List.sum_nil, List.replicate_zero, List.append_nil]
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      have hnotlt : ¬ i.val < (polyDegrees p).length := by omega
      simp only [transition, hnotlt, ↓reduceDIte]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp; omega) rfl (by simp)
        (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | succ rem ihRem =>
      intro i wL hrem hwL
      have hilt : i.val < (polyDegrees p).length := by omega
      let deg := (polyDegrees p)[i.val]'hilt
      have hdropSplit : (polyDegrees p).drop i.val = deg :: (polyDegrees p).drop (i.val + 1) :=
        List.drop_eq_getElem_cons hilt
      have hsumSplit : (((polyDegrees p).drop i.val).map fun d => x.length ^ d.val).sum =
          x.length ^ deg.val +
            (((polyDegrees p).drop (i.val + 1)).map fun d => x.length ^ d.val).sum := by
        rw [hdropSplit, List.map_cons, List.sum_cons]
      have hw0 : HeadsInWindow S { base with wTape := listTape wL, wPos := wL.length } :=
        hwBase wL wL.length _ (by omega) (by omega)
          (fun _ => by simp [base, afterParseWS, initWorkState])
      by_cases hd0 : deg.val = 0
      · have hw1 : HeadsInWindow S
            { base with wTape := listTape (wL ++ [false]), wPos := (wL ++ [false]).length } :=
          hwBase (wL ++ [false]) (wL ++ [false]).length _ (by simp; omega)
            (by rw [hsumSplit, hd0, pow_zero] at hwL; simp; omega)
            (fun _ => by simp [base, afterParseWS, initWorkState])
        have s0 : ReachesInWindow M p S
            (view (some (.evalTerm i)) ip
              { base with wTape := listTape wL, wPos := wL.length } [])
            (view (some (.evalTerm ⟨i.val + 1, by omega⟩)) ip
              { base with
                wTape := listTape (wL ++ [false])
                wPos := (wL ++ [false]).length } []) := by
          apply ReachesInWindow.single _ hw0 hw1
          rw [step_view]
          simp only [transition, hilt, ↓reduceDIte, deg, hd0]
          exact command_apply_view (moveInputPos_zero _)
            rfl (by simp) rfl (by simp) (listTape_update_append wL false) (by simp) rfl (by simp)
            (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
        have s1 := ihRem ⟨i.val + 1, by omega⟩ (wL ++ [false]) (by dsimp; omega)
          (by
            simp only [List.length_append, List.length_singleton]
            rw [hsumSplit, hd0, pow_zero] at hwL; omega)
        have hwlEq : (wL ++ [false]) ++ List.replicate
              (((polyDegrees p).drop (i.val + 1)).map fun d => x.length ^ d.val).sum false =
            wL ++ List.replicate
              (((polyDegrees p).drop i.val).map fun d => x.length ^ d.val).sum false := by
          rw [hsumSplit, hd0, pow_zero, List.append_assoc, List.singleton_append,
            ← List.replicate_succ, Nat.add_comm]
        simpa only [hwlEq] using s0.join s1
      · have hjlt : deg.val - 1 < p.natDegree := by have := deg.isLt; omega
        have s0 : ReachesInWindow M p S
            (view (some (.evalTerm i)) ip
              { base with wTape := listTape wL, wPos := wL.length } [])
            (view (some (.evalCheck ⟨i.val, hilt⟩ ⟨deg.val - 1, hjlt⟩)) ip
              { base with wTape := listTape wL, wPos := wL.length } []) := by
          apply ReachesInWindow.single _ hw0 hw0
          rw [step_view]
          simp only [transition, hilt, ↓reduceDIte, deg, hd0]
          exact command_apply_view (moveInputPos_zero _)
            rfl (by simp) rfl (by simp) rfl (by simp) rfl (by simp)
            (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
        have hpowEq : x.length * x.length ^ (deg.val - 1) = x.length ^ deg.val := by
          conv_rhs => rw [show deg.val = (deg.val - 1) + 1 by omega, pow_succ']
        have s1 := hcheck (deg.val - 1) hjlt ⟨i.val, hilt⟩
          (by change deg.val - 1 < deg.val; omega) 0 wL
          base.ctrPos (Nat.zero_le _)
          (by rw [Nat.sub_zero, hpowEq]; rw [hsumSplit] at hwL; omega)
          (fun _ _ => rfl) rfl (fun _ _ => by simp [base, afterParseWS, initWorkState])
        have hnotlt : ¬ (deg.val - 1) + 1 < ((polyDegrees p)[i.val]'hilt).val := by
          change ¬ (deg.val - 1) + 1 < deg.val; omega
        have hupdZero : Function.update base.ctrPos ⟨deg.val - 1, hjlt⟩ 0 = base.ctrPos :=
          Function.update_eq_self_iff.mpr rfl
        simp only [Nat.sub_zero, hpowEq, hnotlt, ↓reduceDIte, hupdZero] at s1
        let wL1 := wL ++ List.replicate (x.length ^ deg.val) false
        have s2 := ihRem ⟨i.val + 1, by omega⟩ wL1 (by dsimp; omega)
          (by simp only [wL1, List.length_append, List.length_replicate]
              rw [hsumSplit] at hwL; omega)
        have hwlEq : wL1 ++ List.replicate
              (((polyDegrees p).drop (i.val + 1)).map fun d => x.length ^ d.val).sum false =
            wL ++ List.replicate
              (((polyDegrees p).drop i.val).map fun d => x.length ^ d.val).sum false := by
          simp only [wL1, List.append_assoc, ← List.replicate_add, ← hsumSplit]
        simpa only [hwlEq] using s0.join (s1.join s2)
  have h1 := hterms (polyDegrees p).length ⟨0, Nat.zero_lt_succ _⟩ [] (by simp)
    (by simp [sum_pow_polyDegrees]; omega)
  simp only [List.drop_zero, sum_pow_polyDegrees, List.nil_append, List.length_replicate] at h1
  -- Rewind `wTape` from `m - 1` back to `0`:
  let m := p.eval x.length
  let wFull := List.replicate m false
  have hrewW : ∀ (pos : ℕ), pos ≤ m →
      ReachesInWindow M p S
        (view (some .rewindWInit) ip
          { base with wTape := listTape wFull, wPos := (pos : ℤ) - 1 } [])
        (view (some .loadWSeek) ip { base with wTape := listTape wFull } []) := by
    intro pos
    induction pos with
    | zero =>
      intro _
      have hw0 := hwBase wFull ((0 : ℤ) - 1) base.ctrPos (by omega) (by omega)
        (fun _ => by simp [base, afterParseWS, initWorkState])
      have hw1 := hwBase wFull 0 base.ctrPos (by omega) (by omega)
        (fun _ => by simp [base, afterParseWS, initWorkState])
      apply ReachesInWindow.single _ hw0 hw1
      rw [step_view]
      have hrw : listTape wFull ((0 : ℤ) - 1) = none := by simpa using listTape_at_neg_one wFull
      simp only [transition, tapeFn_apply_tW, hrw]
      exact command_apply_view (moveInputPos_zero _)
        rfl (by simp) rfl (by simp) rfl (by simp)
        rfl (by simp) (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
    | succ pos ih =>
      intro hle
      have hw0 := hwBase wFull (((pos + 1 : ℕ) : ℤ) - 1) base.ctrPos (by omega) (by omega)
        (fun _ => by simp [base, afterParseWS, initWorkState])
      have hw1 := hwBase wFull ((pos : ℤ) - 1) base.ctrPos (by omega) (by omega)
        (fun _ => by simp [base, afterParseWS, initWorkState])
      have s0 : ReachesInWindow M p S
          (view (some .rewindWInit) ip
            { base with wTape := listTape wFull, wPos := ((pos + 1 : ℕ) : ℤ) - 1 } [])
          (view (some .rewindWInit) ip
            { base with wTape := listTape wFull, wPos := (pos : ℤ) - 1 } []) := by
        apply ReachesInWindow.single _ hw0 hw1
        rw [step_view]
        have hrw : listTape wFull (((pos + 1 : ℕ) : ℤ) - 1) = some false := by
          have : (((pos + 1 : ℕ) : ℤ) - 1) = (pos : ℤ) := by omega
          rw [this, listTape_at_nat, List.getElem?_eq_getElem (by simp [wFull]; omega)]
          simp [wFull]
        simp only [transition, tapeFn_apply_tW, hrw]
        exact command_apply_view (moveInputPos_zero _)
          rfl (by simp) rfl (by simp) rfl (by simp; omega) rfl (by simp)
          (fun _ => rfl) (fun _ => by simp) (fun _ _ => rfl) (fun _ _ => by simp)
      exact s0.join (ih (by omega))
  exact h1.join (hrewW m le_rfl)


end

end MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Internal
