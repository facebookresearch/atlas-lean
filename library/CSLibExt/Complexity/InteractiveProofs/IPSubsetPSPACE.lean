/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Correct
import CSLibExt.Computability.Complexity.CookLevin.Precompute
import MathlibExt.Computability.TuringMachine.Composition

/-!
# IP ⊆ PSPACE

Every decision problem with an interactive proof is decidable in polynomial space. The optimal
acceptance count of the best prover, `optC`, is evaluated by a register program (procedure
bodies `body`, main command `mainC`) that recurses over the rounds and enumerates messages,
replies and coin strings, calling the polynomial-time verifier functions as oracles. Its run stays
within a polynomial bound on the depth and on every register, and the interpreter
`mem_PSPACE_of_exec` turns such a run into a polynomial-space multi-tape Turing machine.

## Main results

- `Cslib.Complexity.InteractiveProofs.ip_subset_pspace`: `IP ⊆ PSPACE`.

## References

- A. Shamir, "IP = PSPACE", Journal of the ACM 39 (1992), 869-877.
- S. Arora and B. Barak, Computational Complexity: A Modern Approach, Cambridge University
  Press, 2009, Section 8.3.
-/

namespace Cslib.Complexity.InteractiveProofs

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
  Cslib.Complexity.Classes Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
open Cslib.Complexity.DenseSAT.Converter (encSnd bitEncode_list)

namespace IPSubsetPSPACE

/-- **The two verifier oracles.** Oracle `true` runs the machine `m`, oracle `false` the machine
`d`. -/
private noncomputable def mkOracle (m d : Turing.FinTM2) (ιm : Bool → m.Γ m.k₀)
    (ιd : Bool → d.Γ d.k₀)
    (om : Bool → m.Γ m.k₁) (od : Bool → d.Γ d.k₁) (vm : m.Γ m.k₁ → Bool)
    (vd : d.Γ d.k₁ → Bool) (hm : ∀ b, vm (om b) = b) (hd : ∀ b, vd (od b) = b)
    (Tm Td : Polynomial ℕ) : Oracle Bool where
  V j := match j with | true => m | false => d
  ι j := match j with | true => ιm | false => ιd
  oI j := match j with | true => om | false => od
  oV j := match j with | true => vm | false => vd
  hoV j := match j with | true => hm | false => hd
  T j := match j with | true => Tm | false => Td

private theorem sum_map_le {α : Type} (f : α → ℕ) (c : ℕ) :
    ∀ l : List α, (∀ e ∈ l, f e ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have h2 := sum_map_le f c l (fun e he => h e (by simp [he]))
    simp [Nat.succ_mul]; omega

private theorem length_tr (ps : List (List Bool × List Bool)) : (tr ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [tr] at ih ⊢; omega

private theorem length_rep_le {cap rnd : ℕ} {ps : List (List Bool × List Bool)}
    (h : Valid cap rnd ps) : (rep ps).length ≤ 2 * rnd * (2 * cap + 1) := by
  have h1 : (rep ps).length = ((tr ps).map fun e => 2 * e.length + 1).sum := by
    simp [rep, List.length_flatten, List.map_reverse, List.sum_reverse, Function.comp_def]
  have h2 := sum_map_le (fun e : List Bool => 2 * e.length + 1) (2 * cap + 1) (tr ps)
    (fun e he => by have := h.2 e he; simp; omega)
  rw [h1]
  refine le_trans h2 ?_
  rw [length_tr]
  exact Nat.mul_le_mul_right _ (by have := h.1; omega)

private theorem length_wr_le {cap rnd : ℕ} {ps : List (List Bool × List Bool)}
    (h : Valid cap rnd ps) (x w : List Bool) :
    (wr x w (tr ps)).length ≤
      6 * x.length + 6 * w.length + 2 + 2 * rnd * (6 * cap + 1) := by
  have h1 := length_wr_append x w [] (tr ps)
  simp only [List.nil_append] at h1
  rw [h1, wr_nil]
  simp only [List.length_append, List.length_reverse, length_delimit, length_encSnd]
  have h2 := sum_map_le (fun e : List Bool => 2 * (3 * e.length) + 1) (6 * cap + 1) (tr ps)
    (fun e he => by have := h.2 e he; omega)
  have h3 : (tr ps).length * (6 * cap + 1) ≤ 2 * rnd * (6 * cap + 1) := by
    rw [length_tr]; exact Nat.mul_le_mul_right _ (by have := h.1; omega)
  omega

end IPSubsetPSPACE

open IPSubsetPSPACE Cslib.Complexity.CookLevin.Precompute in
/-- **IP is contained in PSPACE.** Every decision problem with an interactive proof system is
decidable by a multi-tape Turing machine in polynomial space. Here an interactive proof system is a
polynomial-time verifier exchanging polynomially many messages of polynomial length with a
prover such that for some prover, members are accepted with probability at least $2/3$, and
against every prover, non-members are accepted with probability at most $1/3$.

Source: A. Shamir, "IP = PSPACE", Journal of the ACM 39 (1992), 869-877; S. Arora and B. Barak,
Computational Complexity: A Modern Approach, Cambridge University Press, 2009, Section 8.3. -/
public theorem ip_subset_pspace : IP ⊆ PSPACE := by
  intro L hL
  obtain ⟨s, r, q, Vmsg, Vdec, ⟨hm⟩, ⟨hd⟩, hspec⟩ := exists_optC_spec_of_mem_IP hL
  let Ω : Oracle Bool := mkOracle hm.tm hd.tm hm.inputAlphabet.invFun hd.inputAlphabet.invFun
    hm.outputAlphabet.invFun hd.outputAlphabet.invFun hm.outputAlphabet hd.outputAlphabet
    (fun b => hm.outputAlphabet.apply_symm_apply b) (fun b => hd.outputAlphabet.apply_symm_apply b)
    hm.time hd.time
  have hmsg : ∀ a, Ω.Ret true (bitEncode a) (bitEncode (Vmsg a)) := fun a =>
    ⟨(hm.outputsFun a).steps, (hm.outputsFun a).steps_le_m, (hm.outputsFun a).evals_in_steps⟩
  have hdec : ∀ a, Ω.Ret false (bitEncode a) (bitEncode (Vdec a)) := fun a =>
    ⟨(hd.outputsFun a).steps, (hd.outputsFun a).steps_le_m, (hd.outputsFun a).evals_in_steps⟩
  obtain ⟨pB, hpB⟩ : ∃ p, MetaMathlibExt.TM2Composition.pushBound hm.tm = p := ⟨_, rfl⟩
  -- the output length of the message function
  have hout : ∀ a, (encSnd (Vmsg a)).length ≤ (bitEncode a).length +
      pB * hm.time.eval (bitEncode a).length := by
    intro a
    have hle : (hm.outputsFun a).steps ≤ hm.time.eval (bitEncode a).length :=
      (hm.outputsFun a).steps_le_m
    have h1 := MetaMathlibExt.TM2Composition.length_iter hm.tm hm.tm.k₁ _
      (Turing.initList hm.tm ((bitEncode a).map hm.inputAlphabet.invFun))
      (Turing.haltList hm.tm ((bitEncode (Vmsg a)).map hm.outputAlphabet.invFun))
      (hm.outputsFun a).evals_in_steps
    have h2 := MetaMathlibExt.TM2Composition.initList_stk_length_le hm.tm
      ((bitEncode a).map hm.inputAlphabet.invFun) hm.tm.k₁
    rw [MetaMathlibExt.TM2Composition.haltList_stk_self, hpB] at h1
    simp only [List.length_map] at h1 h2
    rw [← bitEncode_list]
    have h3 := Nat.mul_le_mul_left pB hle
    omega
  set cs := coeffs s
  set cq := coeffs q
  set cr := coeffs r
  -- the register bound and the depth bound as polynomials
  let Xp : Polynomial ℕ := Polynomial.X
  let Wp : Polynomial ℕ := Polynomial.C 6 * Xp + Polynomial.C 6 * s + Polynomial.C 2 +
    Polynomial.C 2 * r * (Polynomial.C 6 * q + 1)
  let Lp : Polynomial ℕ := Wp + Polynomial.C pB * hm.time.comp Wp +
    Polynomial.C 2 * r * (Polynomial.C 2 * q + 1) +
    r * (Polynomial.C 8 * q + Polynomial.C 4 * (s + Polynomial.C 2) + Polynomial.C 12) +
    (s + Polynomial.C 2) + q + s + r + Xp + Polynomial.C cs.sum * (Xp + 1) ^ cs.length +
    Polynomial.C cq.sum * (Xp + 1) ^ cq.length + Polynomial.C cr.sum * (Xp + 1) ^ cr.length + 1
  let Bp : Polynomial ℕ := Lp + r * (Polynomial.C 8 * q + Polynomial.C 200) +
    Polynomial.C 4 * s + Polynomial.C 200
  refine mem_PSPACE_of_exec (R := Reg) (J := Bool) (P := Pr)
    ⟨body, mainC cs cq cr, .X, .RES⟩ Ω Bp (fun x => L x) (fun x => ?_)
  obtain ⟨n, hn⟩ : ∃ v, x.length = v := ⟨_, rfl⟩
  obtain ⟨sv, hsv⟩ : ∃ v, hornVal cs x.length 0 = v := ⟨_, rfl⟩
  obtain ⟨cap, hcap⟩ : ∃ v, hornVal cq x.length 0 = v := ⟨_, rfl⟩
  obtain ⟨rnd, hrnd⟩ : ∃ v, hornVal cr x.length 0 = v := ⟨_, rfl⟩
  have es : s.eval x.length = sv := (hornVal_coeffs s _).symm.trans hsv
  have eq' : q.eval x.length = cap := (hornVal_coeffs q _).symm.trans hcap
  have er : r.eval x.length = rnd := (hornVal_coeffs r _).symm.trans hrnd
  obtain ⟨Wf, hWf⟩ : ∃ W, W = 6 * n + 6 * sv + 2 + 2 * rnd * (6 * cap + 1) := ⟨_, rfl⟩
  obtain ⟨Lf, hLf⟩ : ∃ v, v = Wf + pB * hm.time.eval Wf + 2 * rnd * (2 * cap + 1) +
      rnd * (8 * cap + 4 * (sv + 2) + 12) + (sv + 2) + cap + sv + rnd + n +
      cs.sum * (n + 1) ^ cs.length + cq.sum * (n + 1) ^ cq.length +
      cr.sum * (n + 1) ^ cr.length + 1 := ⟨_, rfl⟩
  have hLe : Lp.eval x.length = Lf := by
    rw [hLf, hWf, ← hn, ← es, ← eq', ← er]
    simp only [Lp, Wp, Xp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_comp]
  have hBe : Bp.eval x.length = Lf + rnd * (8 * cap + 200) + 4 * sv + 200 := by
    simp only [Bp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hLe, es, eq', er]
  have g : GB Vmsg x sv cap rnd (sv + 2) Lf := by
    refine ⟨by omega, rfl, by omega, fun ps hps => ?_, fun ps hps w hw => ?_,
      fun ps hps w hw p hp => ?_, ?_⟩
    · have := length_rep_le hps; omega
    · have := length_wr_le hps x w; rw [hw, hn] at this; omega
    · have h1 := length_wr_le hps x w
      rw [hw, hn, ← hWf] at h1
      have h2 := hout (x, w, p)
      rw [← reverse_wr, List.length_reverse] at h2
      have h3 : (wr x w p).length ≤ Wf := le_trans hp h1
      have h4 := Nat.mul_le_mul_left pB (MetaMathlibExt.TM2Composition.eval_mono hm.time h3)
      omega
    · simp only [sblk]; omega
  rw [← hsv, ← hcap, ← hrnd] at g
  obtain ⟨s', hex, hres⟩ := exec_mainC hmsg hdec (B := Bp.eval x.length) g
    (by rw [hBe]; omega) (by rw [hBe]; simp only [dOpt]; rw [hsv, hcap, hrnd]; omega)
    (by rw [hn]; omega) (by rw [hn]; omega) (by rw [hn]; omega)
  refine ⟨s', hex, ?_⟩
  rw [hsv, hcap, hrnd] at hres
  have hsp := hspec x
  rw [es, eq', er] at hsp
  rw [hres]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hsp]

end Cslib.Complexity.InteractiveProofs
