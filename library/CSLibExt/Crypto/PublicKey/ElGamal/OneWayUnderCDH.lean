/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions
public import CSLibExt.Crypto.PublicKey.ElGamalCPA
public import CSLibExt.Crypto.PublicKey.OneWayAndUnpredictabilityPackage
import CSLibExt.Crypto.Framework.Negligible

/-!
# One-wayness of ElGamal under computational Diffie–Hellman hardness
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.ElGamal

open Framework (AsymptoticallySecure winProb winProb_bind_map_mono)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod uniformOfFintype_map_equiv)

private theorem recoveryWin_le_cdhAdvantage {G R : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] [Fintype R] [Nonempty R] {q : ℕ} [NeZero q] (g : G) (hg : g ^ q = 1)
    (A : G → G × G → R → Option G) :
    winProb (oneWayRecoveryGame (scheme q g) fun u c =>
      (uniformOfFintype R).map (A u c)) ≤
      Assumptions.cdhAdvantage q g (fun u v (zr : G × R) =>
        ((A u (v, zr.1) zr.2).map (fun m => zr.1 / m)).getD 1) := by
  let e : ZMod q × G × ZMod q × R ≃ ZMod q × ZMod q × G × R :=
    { toFun := fun ⟨x, m, y, r⟩ => (x, y, gpow (publicKey g x) y * m, r)
      invFun := fun ⟨x, y, z, r⟩ => (x, z / gpow (publicKey g x) y, y, r)
      left_inv := by rintro ⟨x, m, y, r⟩; simp only [mul_div_cancel_left]
      right_inv := by rintro ⟨x, y, z, r⟩; simp only [mul_div_cancel] }
  let f : ZMod q × G × ZMod q × R → Bool := fun ⟨x, m, y, r⟩ =>
    decide (A (publicKey g x) (encrypt g (publicKey g x) m y) r = some m)
  have hgame : (oneWayRecoveryGame (scheme q g) fun u c =>
      (uniformOfFintype R).map (A u c)) =
      (uniformOfFintype (ZMod q × G × ZMod q × R)).map f := by
    simp only [oneWayRecoveryGame, scheme, ← uniformOfFintype_prod,
      PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  rw [hgame, Assumptions.cdhAdvantage, Assumptions.cdhGame, ← uniformOfFintype_map_equiv e,
    PMF.map_comp]
  rw [← uniformOfFintype_prod (ZMod q) (G × ZMod q × R)]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  apply winProb_bind_map_mono
  intro x _ ⟨m, y, r⟩ h
  have hA : A (publicKey g x) (encrypt g (publicKey g x) m y) r = some m :=
    of_decide_eq_true h
  change decide (((A (publicKey g x) (encrypt g (publicKey g x) m y) r).map
    (fun m' => (gpow (publicKey g x) y * m) / m')).getD 1 = gpow g (x * y)) = true
  rw [hA]
  simp [publicKey, gpow_mul hg]

/-- **ElGamal is one-way under CDH.** For each security parameter `n`, fix a finite commutative
group `G n` with decidable equality and nonzero order `q n`, and an element `g n` of that group.
ElGamal uses independent uniform exponents in `ZMod (q n)`, a uniform group message, and never
returns an encryption error. Recovery adversaries use uniform coins in a finite nonempty type
`R n` and may return no guess; the CDH solvers have an additional independent uniform group coin.

If every admissible CDH solver family has negligible success, then every admissible ElGamal
adversary family has negligible message-recovery probability. The two classes of adversaries
are supplied as predicates, and admissibility must be preserved by the specified reduction;
no running-time model is built into the theorem. Prime-order groups equipped with a generator
are a special case.

Sources: D. Pointcheval, *Chosen-Ciphertext Security for Any One-Way Cryptosystem*, Public Key
Cryptography (PKC 2000), LNCS 1751, Section 2.1 (not read; unverified); A. Menezes, P. van Oorschot
and S. Vanstone, *Handbook of Applied Cryptography*, CRC Press, 1996, Note 8.23 (not read;
unverified). -/
theorem oneWay_of_cdh {G R : ℕ → Type*} [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)]
    [∀ n, DecidableEq (G n)] [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] (g : (n : ℕ) → G n)
    (hcard : ∀ n, Fintype.card (G n) = q n)
    (AdmRecovery : ((n : ℕ) → G n → (G n × G n) → R n → Option (G n)) → Prop)
    (AdmCDH : ((n : ℕ) → G n → G n → (G n × R n) → G n) → Prop)
    (hred : ∀ A, AdmRecovery A → AdmCDH fun n u v zr =>
      ((A n u (v, zr.1) zr.2).map (fun m => zr.1 / m)).getD 1)
    (hCDH : AsymptoticallySecure (fun n B => winProb (Assumptions.cdhGame (q n) (g n) B))
      AdmCDH) :
    (oneWayAndUnpredictability
      (fun n => let S := scheme (q n) (g n)
        ⟨S.gen, fun u m => (S.enc u m).map some, fun x c => c.bind (S.dec x)⟩)
      (fun A => ∃ B, AdmRecovery B ∧ A = fun n u c =>
        (uniformOfFintype (R n)).map fun r => c.bind fun c' => B n u c' r)).1 := by
  change IsOneWay _ _
  intro B hB
  obtain ⟨A, hA, rfl⟩ := hB
  refine (hCDH _ (hred A hA)).mono fun n => ?_
  have hg : g n ^ q n = 1 := hcard n ▸ pow_card_eq_one
  simpa only [oneWayRecoveryGame, PMF.bind_map, Function.comp_def, Option.bind,
    Assumptions.cdhAdvantage] using recoveryWin_le_cdhAdvantage (g n) hg (A n)

end Cslib.Crypto.PublicKey.ElGamal

end
