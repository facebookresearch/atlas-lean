/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.PublicCoin.TQBF
public import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTime
public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE
public import CSLibExt.Complexity.TQBF.PSPACEHard
public import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Private-coin interactive proofs have public-coin interactive proofs

Every problem $L$ in $\mathrm{PSPACE}$ reduces in polynomial time to TQBF by a map $f$
(`Cslib.Complexity.TQBF.polyManyOneRed_tqbfDec`). The silent public-coin verifier `pcVdec` that
runs Shamir's decision on $f(x)$ with coin blocks of polynomial length is polynomial-time, so
$L$ has a public-coin interactive proof. With `Cslib.Complexity.InteractiveProofs.ip_subset_pspace`
this gives $\mathsf{IP} \subseteq \mathsf{PubIP}$.

* `pspace_subset_pubIP`: $\mathrm{PSPACE} \subseteq \mathsf{PubIP}$.
* `ip_subset_pubIP`: $\mathsf{IP} \subseteq \mathsf{PubIP}$.
-/

@[expose] public section

open Polynomial

namespace Cslib.Complexity.InteractiveProofs.PublicCoin

open Cslib.Complexity.Classes MetaMathlibExt.Complexity.KeyTheorems.GoldwasserSipser
open Cslib.Complexity.TQBFProtocol Cslib.Complexity.QBFArithmetization
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.KeyTheorems.TQBFPSPACEComplete MetaMathlibExt.BitstringEncoding
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

/-! ### Polynomial time -/

/-- **Rearranging coins is polynomial-time.** If the block length $K$, the width $p$ and the count
$L$ are computable in unary in polynomial time and $c$ is polynomial-time, then so is
the map sending $a$ to the coins $c(a)$ rearranged with block length $K(a)$, width $p(a)$ and
count $L(a)$. -/
theorem isPolyTime_rechunk {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
    {K p L : α → ℕ} {c : α → List Bool} (hK : UPoly K) (hp : UPoly p) (hL : UPoly L)
    (hc : IsPolyTime c) : IsPolyTime fun a => rechunk (K a) (p a) (L a) (c a) := by
  have hd : IsPolyTime fun a => (c a).drop (K a) :=
    isPolyTime_congr (isPolyTime_drop hc hK) (fun a => by simp)
  have hd1 : IsPolyTime fun q : α × List Unit => (c q.1).drop (K q.1) :=
    isPolyTime_prod_fst.comp hd
  have hn2 : UPoly fun q : α × List Unit => q.2.length * K q.1 :=
    (upoly_length isPolyTime_prod_snd).mul (isPolyTime_prod_fst.comp hK)
  have hdd : IsPolyTime fun q : α × List Unit =>
      ((c q.1).drop (K q.1)).drop (q.2.length * K q.1) :=
    isPolyTime_congr (isPolyTime_drop hd1 hn2) (fun q => by simp)
  have hg : IsPolyTime fun q : α × List Unit =>
      (((c q.1).drop (K q.1)).drop (q.2.length * K q.1)).take (p q.1) :=
    isPolyTime_congr (isPolyTime_take hdd (isPolyTime_prod_fst.comp hp)) (fun q => by simp)
  refine isPolyTime_congr (isPolyTime_flatMap
    (g := fun a (iu : List Unit) => (((c a).drop (K a)).drop (iu.length * K a)).take (p a))
    (isPolyTime_urange hL) hg) (fun a => ?_)
  simp only [rechunk, List.flatMap_def, List.map_map, Function.comp_def, List.length_replicate]

/-- **The public-coin verifier is polynomial-time.** For a polynomial-time map $f$ and a
polynomial $k$, the decision function of the public-coin verifier for $f$ and $k$ is
polynomial-time. -/
theorem isPolyTime_pcVdec {f : List Bool → List Bool} (hf : IsPolyTime f) (k : Polynomial ℕ) :
    IsPolyTime (pcVdec f k) := by
  have h1 : IsPolyTime fun inp : List Bool × List Bool × List (List Bool) => inp.1 :=
    isPolyTime_prod_fst
  have hy : IsPolyTime fun inp : List Bool × List Bool × List (List Bool) => f inp.1 :=
    h1.comp hf
  have hK : UPoly fun inp : List Bool × List Bool × List (List Bool) => k.eval inp.1.length :=
    UPoly.comp h1 ((upoly_length (polySize k)).congr (g := fun x => k.eval x.length)
      (fun _ => by simp))
  have hp : UPoly fun inp : List Bool × List Bool × List (List Bool) => pcPrime (f inp.1) :=
    UPoly.comp hy ((upoly_of_decoded upoly_tqbfPrime).congr (g := pcPrime) (fun _ => rfl))
  have hL : UPoly fun inp : List Bool × List Bool × List (List Bool) => tqbfRounds (f inp.1) :=
    UPoly.comp hy ((upoly_length isPolyTime_tqbfRounds).congr (g := tqbfRounds)
      (fun _ => by simp))
  have hc : IsPolyTime fun inp : List Bool × List Bool × List (List Bool) => inp.2.1 :=
    isPolyTime_prod_snd.comp isPolyTime_prod_fst
  have ht : IsPolyTime fun inp : List Bool × List Bool × List (List Bool) => inp.2.2 :=
    isPolyTime_prod_snd.comp isPolyTime_prod_snd
  exact (isPolyTime_fun_pair hy (isPolyTime_fun_pair (isPolyTime_rechunk hK hp hL hc) ht)).comp
    isPolyTime_tqbfVdec

/-! ### Counting coin strings -/

-- Every coin string is accepted.
theorem three_mul_ncard_ge_of_forall {n : ℕ} {S : Set (Fin n → Bool)} (h : ∀ c, c ∈ S) :
    3 * S.ncard ≥ 2 * 2 ^ n := by
  rw [Set.eq_univ_of_forall h, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

-- No coin string is accepted.
theorem three_mul_ncard_le_of_forall {n : ℕ} {S : Set (Fin n → Bool)} (h : ∀ c, c ∉ S) :
    3 * S.ncard ≤ 2 ^ n := by
  rw [Set.eq_empty_of_forall_notMem h, Set.ncard_empty]
  simp

-- The number of elements of a set of coin strings is that of the corresponding finite set.
theorem ncard_setOf_eq_card {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    Set.ncard {c | P c} = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  simp

-- A verifier that rejects every transcript loses every public-coin game.
theorem pubIPGame_eq_false_of_vdec {cap chunk T : ℕ}
    {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {Vdec : List Bool × List Bool × List (List Bool) → Bool}
    {P : List Bool × List (List Bool) → List Bool} {x coins : List Bool}
    (h : ∀ t, Vdec (x, coins, t) = false) :
    PubIPGame cap chunk Vmsg Vdec P x coins T T [] = false := by
  cases hg : PubIPGame cap chunk Vmsg Vdec P x coins T T []
  · rfl
  · rw [pubIPGame_eq_IPGame cap chunk Vmsg Vdec P x coins T T [] (by simp)] at hg
    have hv := vdec_runT_of_IPGame cap T [] hg
    rw [h] at hv
    exact absurd hv Bool.false_ne_true

/-! ### PSPACE has public-coin interactive proofs -/

/-- **PSPACE has public-coin interactive proofs.** Every decision problem in $\mathrm{PSPACE}$
is in $\mathsf{PubIP}$. -/
theorem pspace_subset_pubIP : PSPACE ⊆ PubIP := by
  intro L hL
  obtain ⟨f, hf, hred⟩ := Cslib.Complexity.TQBF.polyManyOneRed_tqbfDec L hL
  obtain ⟨qc, hqc⟩ := (UPoly.comp hf
    ((upoly_length isPolyTime_tqbfCap).congr (g := tqbfCap) (fun _ => by simp))).length_bound
  obtain ⟨qr, hqr⟩ := (UPoly.comp hf
    ((upoly_length isPolyTime_tqbfRounds).congr (g := tqbfRounds) (fun _ => by simp))).length_bound
  have hkx : ∀ x : List Bool,
      tqbfCap (f x) ≤ (qc.comp (Polynomial.C 3 * Polynomial.X)).eval x.length := by
    intro x
    have h := hqc x
    rw [length_encode_bits] at h
    simpa [Polynomial.eval_comp] using h
  have hrx : ∀ x : List Bool,
      tqbfRounds (f x) + 1 ≤ (qr.comp (Polynomial.C 3 * Polynomial.X) + 1).eval x.length := by
    intro x
    have h := hqr x
    rw [length_encode_bits] at h
    simpa [Polynomial.eval_comp] using h
  refine ⟨qr.comp (Polynomial.C 3 * Polynomial.X) + 1, qc.comp (Polynomial.C 3 * Polynomial.X),
    qc.comp (Polynomial.C 3 * Polynomial.X), pcVmsg, pcVdec f (qc.comp (Polynomial.C 3 *
      Polynomial.X)), isPolyTime_fun_const _, isPolyTime_pcVdec hf _, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    rw [hred] at hx
    cases hd : bitDecode (α := List (Bool × ℕ) × CNF) (f x) with
    | none =>
      rw [tqbfDec_eq_false_of_none hd] at hx
      exact absurd hx Bool.false_ne_true
    | some i =>
      obtain ⟨Q, φ⟩ := i
      obtain ⟨hperm, hcl, hev⟩ := (tqbfDec_eq_true_iff hd).1 hx
      have hwf : wellFormed Q φ = true := (wellFormed_iff Q φ).2 ⟨hperm, hcl⟩
      have hcap := hkx x
      rw [tqbfCap_eq hd] at hcap
      have hpK : tqbfPrime Q φ ≤ (qc.comp (Polynomial.C 3 * Polynomial.X)).eval x.length :=
        le_trans (Nat.le_mul_of_pos_left _ (by omega)) hcap
      have hT := hrx x
      rw [tqbfRounds_eq hd] at hT
      exact ⟨honestPub ((qc.comp (Polynomial.C 3 * Polynomial.X)).eval x.length) (tqbfPrime Q φ)
        Q φ, three_mul_ncard_ge_of_forall fun coins =>
          pcVdec_complete hd hwf hev _ _ hT hpK hcap _ (by simp)⟩
  · intro hx P
    rw [hred] at hx
    cases hd : bitDecode (α := List (Bool × ℕ) × CNF) (f x) with
    | none =>
      refine three_mul_ncard_le_of_forall fun coins hc => ?_
      have hc' : PubIPGame _ _ pcVmsg (pcVdec f (qc.comp (Polynomial.C 3 * Polynomial.X))) P x
          (List.ofFn coins) _ _ [] = true := hc
      rw [pubIPGame_eq_false_of_vdec (fun t => by
        change tqbfVdec (f x, _, t) = false
        rw [tqbfVdec_eq, hd]
        rfl)] at hc'
      exact Bool.false_ne_true hc'
    | some i =>
      obtain ⟨Q, φ⟩ := i
      cases hwf : wellFormed Q φ with
      | false =>
        refine three_mul_ncard_le_of_forall fun coins hc => ?_
        have hc' : PubIPGame _ _ pcVmsg (pcVdec f (qc.comp (Polynomial.C 3 * Polynomial.X))) P x
            (List.ofFn coins) _ _ [] = true := hc
        rw [pubIPGame_eq_false_of_vdec (fun t => by
          change tqbfVdec (f x, _, t) = false
          rw [tqbfVdec_eq, hd]
          change (wellFormed Q φ && _) = false
          rw [hwf, Bool.false_and])] at hc'
        exact Bool.false_ne_true hc'
      | true =>
        have hev : ¬ EvalQBF Q φ (fun _ => false) := by
          intro hev
          obtain ⟨hperm, hcl⟩ := (wellFormed_iff Q φ).1 hwf
          rw [(tqbfDec_eq_true_iff hd).2 ⟨hperm, hcl, hev⟩] at hx
          exact Bool.false_ne_true hx.symm
        have hcap := hkx x
        rw [tqbfCap_eq hd] at hcap
        have hpK : tqbfPrime Q φ ≤ (qc.comp (Polynomial.C 3 * Polynomial.X)).eval x.length :=
          le_trans (Nat.le_mul_of_pos_left _ (by omega)) hcap
        have hT := hrx x
        rw [tqbfRounds_eq hd] at hT
        rw [ncard_setOf_eq_card]
        exact card_pcVdec_le hd hwf hev _ _ hT hpK P

/-- **Private coins give public coins.** Every decision problem with a (private-coin)
interactive proof has a public-coin interactive proof: $\mathsf{IP} \subseteq \mathsf{PubIP}$. -/
theorem ip_subset_pubIP : IP ⊆ PubIP :=
  fun _ hL => pspace_subset_pubIP (ip_subset_pspace hL)

end Cslib.Complexity.InteractiveProofs.PublicCoin
