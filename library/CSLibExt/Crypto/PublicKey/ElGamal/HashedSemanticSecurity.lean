/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.PublicKey.KEM
public import CSLibExt.Crypto.PublicKey.SecureKDF

/-!
# Semantic security of hashed ElGamal

Hashed ElGamal is the hybrid scheme `KEM.hybrid (KEM.dhKEM q g H) D`: the Diffie–Hellman KEM
`KEM.dhKEM q g H` encapsulates under the public key `u = g ^ α` by sending `v = g ^ β` and derives
the key `H (u ^ β)` from the shared secret alone, and the symmetric cipher `D`, with `ℓ`-bit keys,
encrypts the message under that key. The bounds assume `g ^ q = 1`, uniform cipher keys, cipher
encryption that applies a deterministic map to uniform coins, and adversaries with uniform coins.

* `groupKDFAdvantage q g H D`: the advantage of a distinguisher `D` between `H (g ^ γ)`, for a
  uniform exponent `γ`, and a uniform `ℓ`-bit key. `negligibleAdv_groupKDFAdvantage`: it is
  negligible for every admissible family of distinguishers when `H` is a secure KDF in the sense of
  `KDF.IsSecureGroupKDF` with singleton seeds.
* `kdfDistinguisher q g E`: the KDF distinguisher that runs a key-exchange eavesdropper `E` on a
  fresh Diffie–Hellman transcript and its candidate key. `advantage_ddhRand_kdfRand`: its KDF
  advantage is the distance between the random DDH world of `DHSecurity.kdfDist H E` and the
  uniform-key world `DHSecurity.kdfRand q g E`.
* `advantage_pubCpaExp_hybrid_dhKEM_le`: the semantic-security advantage of an adversary is at most
  the DDH advantages of two reductions, plus the KDF advantages of two reductions, plus the
  advantage of the cipher reduction `KEM.demReduction`, which makes no encryption queries.
* `semanticallySecure`: the bound with twice one DDH advantage and twice one KDF advantage, and
  semantic security (`Framework.PubCPASecure`) of a family of hashed ElGamal schemes when DDH holds,
  the key-derivation functions are a secure KDF and the ciphers are one-time secure, for classes of
  admissible adversaries that contain the reductions.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.ElGamal.Hashed

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.KEM
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod uniformOfFintype_map_equiv)

/-! ### Key derivation from `g ^ γ` for a uniform exponent `γ` -/

section KDF

variable {G : Type*} [Group G] {q : ℕ} [NeZero q] (g : G) {ℓ : ℕ}

variable (q) in
/-- **Advantage against a key-derivation function on a group.** Let $G$ be a group, $g \in G$,
$q \ge 1$ a natural number and $H : G \to \{0, 1\}^{\ell}$ a function, and let $D$ be a
distinguisher that maps the empty side information $()$ and an $\ell$-bit string to a distribution
on bits. Its advantage is
$|\Pr[D((), H(g^{\gamma})) = 1] - \Pr[D((), k) = 1]|$, for $\gamma \in \mathbb{Z}/q\mathbb{Z}$
and $k \in \{0, 1\}^{\ell}$ drawn uniformly, where $g^{\gamma}$ is $g^{n}$ for the representative
$n \in \{0, \dots, q - 1\}$ of $\gamma$. This is the quantity that `KDF.IsSecureGroupKDF` bounds
when the seeds are trivial (`negligibleAdv_groupKDFAdvantage`).

Source: derived here, after `KDF.IsSecureGroupKDF`. -/
noncomputable def groupKDFAdvantage (H : G → (Fin ℓ → Bool))
    (D : Unit × (Fin ℓ → Bool) → PMF Bool) : ℝ :=
  advantage ((uniformOfFintype (ZMod q)).bind fun γ => D ((), H (gpow g γ)))
    ((uniformOfFintype (Fin ℓ → Bool)).bind fun k => D ((), k))

variable (q) in
/-- **KDF distinguisher from a key-exchange eavesdropper.** Let $G$ be a group, $g \in G$ and
$q \ge 1$ a natural number, and let $E$ be an eavesdropper that maps two elements of $G$, an
$\ell$-bit key and coins in a finite nonempty set $S$ to a bit. On the side information $()$ and an
$\ell$-bit string $k$, the distinguisher draws $x, y \in \mathbb{Z}/q\mathbb{Z}$ and $s \in S$
uniformly and independently and outputs $E(g^{x}, g^{y}, k, s)$, where $g^{a}$ is $g^{n}$ for the
representative $n \in \{0, \dots, q - 1\}$ of $a$.

Source: derived here. -/
noncomputable def kdfDistinguisher {S : Type*} [Fintype S] [Nonempty S]
    (E : G → G → (Fin ℓ → Bool) → S → Bool) (p : Unit × (Fin ℓ → Bool)) : PMF Bool :=
  (uniformOfFintype (ZMod q × ZMod q × S)).map fun ω => E (gpow g ω.1) (gpow g ω.2.1) p.2 ω.2.2

/-- **A secure KDF has negligible advantage against every admissible distinguisher.** For each
$n \in \mathbb{N}$ let $G_n$ be a finite group, $g_n \in G_n$, $q_n \ge 1$ a natural number and
$H_n : G_n \to \{0, 1\}^{\ell_n}$ a function. Suppose $H$ is a secure KDF for the group family
(`KDF.IsSecureGroupKDF`) with the trivial seed $()$ at every $n$ and the seeded functions
$(r, x) \mapsto H_n(x)$, against the class `Admissible` of families of distinguishers. Then for
every family $D$ in `Admissible` the advantage `groupKDFAdvantage` of $D_n$ against $H_n$ is
negligible: it is bounded by a negligible function (`Framework.NegligibleAdv`).

Source: derived here, after `KDF.IsSecureGroupKDF`. -/
theorem negligibleAdv_groupKDFAdvantage {G : ℕ → Type*} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    {q ℓ : ℕ → ℕ} [∀ n, NeZero (q n)] {g : (n : ℕ) → G n}
    {H : (n : ℕ) → G n → (Fin (ℓ n) → Bool)}
    {Admissible : ((n : ℕ) → Unit × (Fin (ℓ n) → Bool) → PMF Bool) → Prop}
    (hH : KDF.IsSecureGroupKDF q ℓ g (fun _ => PMF.pure ()) (fun n _ => H n) Admissible)
    {D : (n : ℕ) → Unit × (Fin (ℓ n) → Bool) → PMF Bool} (hD : Admissible D) :
    NegligibleAdv fun n => groupKDFAdvantage (q n) (g n) (H n) (D n) := by
  refine NegligibleAdv.of_eventually_le fun c => ?_
  obtain ⟨N, hN⟩ := hH D hD c
  refine ⟨N, fun n hn => le_of_eq_of_le ?_ (hN n hn)⟩
  simp only [groupKDFAdvantage, PMF.pure_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]

end KDF

/-! ### The concrete bound -/

section Concrete

variable {G : Type*} [CommGroup G] {q : ℕ} [NeZero q] (g : G) {ℓ : ℕ}

-- The random DDH world of `kdfDist H E` draws the exponent of the hashed element first.
private theorem ddhRand_kdfDist_eq_bind {S : Type*} [Fintype S] [Nonempty S]
    (H : G → (Fin ℓ → Bool)) (E : G → G → (Fin ℓ → Bool) → S → Bool) :
    ddhRand q g (DHSecurity.kdfDist H E) =
      (uniformOfFintype (ZMod q)).bind fun γ => kdfDistinguisher q g E ((), H (gpow g γ)) := by
  let e : ZMod q × (ZMod q × ZMod q × S) ≃ ZMod q × ZMod q × ZMod q × S :=
    { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
      invFun := fun ω => (ω.2.2.1, ω.1, ω.2.1, ω.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [ddhRand, ← uniformOfFintype_map_equiv e, PMF.map_comp, ← uniformOfFintype_prod,
    PMF.map_bind]
  simp only [kdfDistinguisher, PMF.map_comp, Function.comp_def]
  rfl

-- The uniform-key world draws the key first.
private theorem kdfRand_eq_bind {S : Type*} [Fintype S] [Nonempty S]
    (E : G → G → (Fin ℓ → Bool) → S → Bool) :
    DHSecurity.kdfRand q g E =
      (uniformOfFintype (Fin ℓ → Bool)).bind fun k => kdfDistinguisher q g E ((), k) := by
  let e : (Fin ℓ → Bool) × (ZMod q × ZMod q × S) ≃ ZMod q × ZMod q × (Fin ℓ → Bool) × S :=
    { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
      invFun := fun ω => (ω.2.2.1, ω.1, ω.2.1, ω.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [DHSecurity.kdfRand, ← uniformOfFintype_map_equiv e, PMF.map_comp, ← uniformOfFintype_prod,
    PMF.map_bind]
  simp only [kdfDistinguisher, PMF.map_comp, Function.comp_def]
  rfl

/-- **Replacing $H(g^{z})$, for a uniform exponent $z$, by a uniform key costs the KDF
advantage.** Let $G$ be a commutative group, $g \in G$, $q \ge 1$ a natural number and
$H : G \to \{0, 1\}^{\ell}$ a function, and let $E$ be an eavesdropper that maps two elements of
$G$, an $\ell$-bit key and coins in a finite nonempty set $S$ to a bit. For
$x, y, z \in \mathbb{Z}/q\mathbb{Z}$, $k \in \{0, 1\}^{\ell}$ and $s \in S$ drawn uniformly and
independently, the difference between the probabilities that $E(g^{x}, g^{y}, H(g^{z}), s)$ and
$E(g^{x}, g^{y}, k, s)$ are true, in absolute value, equals the advantage `groupKDFAdvantage` of
`kdfDistinguisher q g E` against $H$. Here
$g^{a}$ is $g^{n}$ for the representative $n \in \{0, \dots, q - 1\}$ of $a$.

Source: derived here. -/
theorem advantage_ddhRand_kdfRand {S : Type*} [Fintype S] [Nonempty S] (H : G → (Fin ℓ → Bool))
    (E : G → G → (Fin ℓ → Bool) → S → Bool) :
    advantage (ddhRand q g (DHSecurity.kdfDist H E)) (DHSecurity.kdfRand q g E) =
      groupKDFAdvantage q g H (kdfDistinguisher q g E) := by
  rw [ddhRand_kdfDist_eq_bind, kdfRand_eq_bind]
  rfl

variable {M C R Rho : Type*} [Fintype R] [Nonempty R] [Fintype Rho] [Nonempty Rho]

/-- **Concrete security of hashed ElGamal.** Let $G$ be a commutative group, $q \ge 1$ a
natural number and $g \in G$ with $g^{q} = 1$; for $u \in G$ and $a \in \mathbb{Z}/q\mathbb{Z}$,
$u^{a}$ is $u^{n}$ for the representative $n \in \{0, \dots, q - 1\}$ of $a$. Let
$H : G \to \{0, 1\}^{\ell}$ be a key-derivation function, and let $D$ be a symmetric cipher with
keys in $\{0, 1\}^{\ell}$, messages in $M$ and ciphertexts in $C$, whose key generation is uniform
and whose encryption of $m$ under $k$ is $\mathrm{enc}(k, m, s)$ for coins $s$ drawn uniformly from
a finite nonempty set $P$. Hashed ElGamal (`hybrid (dhKEM q g H) D`) has public key $u = g^{\alpha}$
for a uniform $\alpha \in \mathbb{Z}/q\mathbb{Z}$, and encrypts $m$ as $(g^{\beta}, c)$, where
$\beta \in \mathbb{Z}/q\mathbb{Z}$ is uniform and $c$ is the encryption of $m$ under the key
$H(u^{\beta})$.

Let $A$ be an adversary against hashed ElGamal whose coins are drawn uniformly from a finite
nonempty set $R$. Its semantic-security advantage is $|p_1 - p_0|$, where $p_b$ is the probability
that $A$ outputs true on the public key and an encryption of the message it chose for the bit $b$.
For a bit $b$, let $B_b$ be the DDH distinguisher with coins $(r, s) \in R \times P$ that, on
$(X, Y, Z)$, runs $A$ with coins $r$ on the public key $X$ and the ciphertext
$(Y, \mathrm{enc}(H(Z), m_b, s))$, where $m_b$ is the message $A$ chooses for $b$ on $X$ with
coins $r$, and outputs its guess (`DHSecurity.kdfDist H` of the guess of `kemReduction`); let
$B'_b$ be the KDF
distinguisher (`kdfDistinguisher`) that, on $((), k)$, draws $x, y \in \mathbb{Z}/q\mathbb{Z}$ and
$(r, s) \in R \times P$ uniformly and does the same on the public key $g^{x}$ and the ciphertext
$(g^{y}, \mathrm{enc}(k, m_b, s))$. Let $C_A$ be the cipher adversary `demReduction`, which draws a
key pair and an encapsulation itself, submits the two messages $A$ chooses, pairs the challenge
ciphertext with the encapsulation, and outputs the guess of $A$ (it makes no encryption queries,
`demReduction_queryBounded`). Then the semantic-security advantage of $A$ is at most
$\mathrm{DDHadv}(B_1) + \mathrm{DDHadv}(B_0) + \mathrm{KDFadv}(B'_1) + \mathrm{KDFadv}(B'_0)$
plus the semantic-security advantage $|p'_1 - p'_0|$ of $C_A$ against $D$. Here $\mathrm{DDHadv}$
is `ddhAdvantage q g` and $\mathrm{KDFadv}$ is `groupKDFAdvantage q g H`.

Source: derived here from `KEM.pubCpaAdvantage_hybrid_le`, after [D. Boneh and V. Shoup, *A
Graduate Course in Applied Cryptography*][boneh2023graduate] (not read; unverified). -/
theorem advantage_pubCpaExp_hybrid_dhKEM_le (hg : g ^ q = 1) (H : G → (Fin ℓ → Bool))
    {D : SymmEncScheme M (Fin ℓ → Bool) C} (hgen : D.gen = uniformOfFintype (Fin ℓ → Bool))
    {encR : (Fin ℓ → Bool) → M → Rho → C}
    (hD : ∀ k m, D.enc k m = (uniformOfFintype Rho).map (encR k m))
    (A : PubCPAAdversary M G (G × C) R) (hA : A.coins = uniformOfFintype R) :
    advantage (pubCpaExp (hybrid (dhKEM q g H) D) A true)
        (pubCpaExp (hybrid (dhKEM q g H) D) A false) ≤
      ddhAdvantage q g (DHSecurity.kdfDist H
          (kemReduction encR (uniformOfFintype Rho) A true).guess) +
        ddhAdvantage q g (DHSecurity.kdfDist H
          (kemReduction encR (uniformOfFintype Rho) A false).guess) +
        groupKDFAdvantage q g H
          (kdfDistinguisher q g (kemReduction encR (uniformOfFintype Rho) A true).guess) +
        groupKDFAdvantage q g H
          (kdfDistinguisher q g (kemReduction encR (uniformOfFintype Rho) A false).guess) +
        advantage (cpaExp D (demReduction (dhKEM q g H) A) true)
          (cpaExp D (demReduction (dhKEM q g H) A) false) := by
  have hk : ∀ b, advantage
      (kemExp (dhKEM q g H) (kemReduction encR (uniformOfFintype Rho) A b) true)
      (kemExp (dhKEM q g H) (kemReduction encR (uniformOfFintype Rho) A b) false) ≤
        ddhAdvantage q g (DHSecurity.kdfDist H
            (kemReduction encR (uniformOfFintype Rho) A b).guess) +
          groupKDFAdvantage q g H
            (kdfDistinguisher q g (kemReduction encR (uniformOfFintype Rho) A b).guess) := by
    intro b
    set B := kemReduction encR (uniformOfFintype Rho) A b
    have hB : B.coins = uniformOfFintype (R × Rho) := by
      simp only [B, kemReduction, hA]
      exact uniformOfFintype_prod R Rho
    rw [kemExp_dhKEM_true g H B hB, kemExp_dhKEM_false g H B hB, DHSecurity.kdfReal_eq_keReal,
      DHSecurity.keReal_eq_ddhReal g hg, ← advantage_ddhRand_kdfRand g H]
    have h := advantage_triangle (DHSecurity.kdfRand q g B.guess)
      (ddhRand q g (DHSecurity.kdfDist H B.guess)) (ddhReal q g (DHSecurity.kdfDist H B.guess))
    have hddh : advantage (ddhRand q g (DHSecurity.kdfDist H B.guess))
        (ddhReal q g (DHSecurity.kdfDist H B.guess)) =
          ddhAdvantage q g (DHSecurity.kdfDist H B.guess) := by
      rw [advantage_comm]
      rfl
    have hc := advantage_comm (DHSecurity.kdfRand q g B.guess)
      (ddhRand q g (DHSecurity.kdfDist H B.guess))
    linarith
  have h := pubCpaAdvantage_hybrid_le (dhKEM q g H) hgen hD A
  rw [pubCpaAdvantage_eq, kemAdvantage_eq, kemAdvantage_eq, cpaAdvantage_eq] at h
  linarith [hk true, hk false]

end Concrete

/-! ### The statement -/

/-- **Hashed ElGamal is semantically secure under DDH and a secure KDF.**

For each security parameter $n \in \mathbb{N}$ let $G_n$ be a finite commutative group, $q_n \ge 1$
a natural number and $g_n \in G_n$ with $g_n^{q_n} = 1$; for $u \in G_n$ and
$a \in \mathbb{Z}/q_n\mathbb{Z}$, $u^{a}$ is $u^{m}$ for the representative
$m \in \{0, \dots, q_n - 1\}$ of $a$. Let $H_n : G_n \to \{0, 1\}^{\ell_n}$ be a key-derivation
function, and let $D_n$ be a symmetric cipher with keys in $\{0, 1\}^{\ell_n}$, messages in a
nonempty set $M_n$ and ciphertexts in $C_n$, whose key generation is uniform and whose encryption
of $m$ under $k$ is $\mathrm{enc}_n(k, m, s)$ for coins $s$ drawn uniformly from a finite nonempty
set $P_n$. Hashed ElGamal $\mathcal{E}_n$ (`hybrid (dhKEM (q n) (g n) (H n)) (D n)`) has a uniform
secret key $\alpha \in \mathbb{Z}/q_n\mathbb{Z}$ and public key $u = g_n^{\alpha}$. It encrypts $m$
as $(v, c)$, where $v = g_n^{\beta}$ for a uniform $\beta \in \mathbb{Z}/q_n\mathbb{Z}$ and $c$ is
the encryption of $m$ by $D_n$ under the key $H_n(u^{\beta})$, derived from the shared secret
alone; it decrypts $(v, c)$ by decrypting $c$ under $H_n(v^{\alpha})$. Adversaries against
$\mathcal{E}_n$ draw their coins from a finite nonempty set $R_n$.

Advantages: the semantic-security advantage of an adversary $A$ against $\mathcal{E}_n$ is
$|p_1 - p_0|$, where $p_b$ is the probability that $A$ outputs true on the public key and an
encryption of the message it chose for the bit $b$, and its CPA advantage `pubCpaAdvantage`, the
bit-guessing advantage $|\Pr[\hat b = b] - 1/2|$ for a uniform bit $b$, is half of it. The DDH
advantage `ddhAdvantage` of a distinguisher of three elements of $G_n$ and uniform coins is
$|P_{\mathrm{real}} - P_{\mathrm{rand}}|$ for the triples $(g_n^{x}, g_n^{y}, g_n^{xy})$ and
$(g_n^{x}, g_n^{y}, g_n^{z})$, with uniform exponents $x, y, z \in \mathbb{Z}/q_n\mathbb{Z}$. The
KDF advantage `groupKDFAdvantage` of a distinguisher of $()$ and an $\ell_n$-bit string is the
difference of its probabilities of outputting true on $((), H_n(g_n^{\gamma}))$ and on $((), k)$,
in absolute value, for a uniform exponent $\gamma \in \mathbb{Z}/q_n\mathbb{Z}$ and a uniform
$k \in \{0, 1\}^{\ell_n}$. The
semantic-security advantage of a cipher adversary against $D_n$ is $|p'_1 - p'_0|$ in the CPA
experiment of $D_n$ (`cpaExp`), and its CPA advantage `cpaAdvantage` is half of it.

Reductions, for an adversary $A$ against $\mathcal{E}_n$ and a bit $b$: the DDH distinguisher
$B_b$ (`DHSecurity.kdfDist (H n)` of the guess of `kemReduction`), with coins
$(r, s) \in R_n \times P_n$, on $(X, Y, Z)$ runs $A$ with coins $r$ on the public key $X$ and the
ciphertext $(Y, \mathrm{enc}_n(H_n(Z), m_b, s))$, where $m_b$ is the message $A$ chooses for $b$ on
$X$ with coins $r$, and outputs its guess; the KDF distinguisher $B'_b$ (`kdfDistinguisher`) on
$((), k)$ draws $x, y \in \mathbb{Z}/q_n\mathbb{Z}$ and $(r, s)$ uniformly and does the same on the
public key $g_n^{x}$ and the ciphertext $(g_n^{y}, \mathrm{enc}_n(k, m_b, s))$; the cipher adversary
$C_A$ (`demReduction`) draws a key pair and an encapsulation itself, submits the two messages $A$
chooses, pairs the challenge ciphertext with the encapsulation and outputs the guess of $A$.

1. For every $n$ and every adversary $A$ against $\mathcal{E}_n$ whose coins are uniform on $R_n$,
   the cipher adversary $C_A$ makes no encryption queries, and there are bits $b$ and $b'$ such
   that the semantic-security advantage of $A$ is at most
   $2\,\mathrm{DDHadv}(B_b) + 2\,\mathrm{KDFadv}(B'_{b'})$ plus the semantic-security advantage of
   $C_A$ against $D_n$.
2. Let `AdmA`, `AdmDDH`, `AdmKDF` and `AdmDEM` be classes of families, indexed by $n$, of
   adversaries against $\mathcal{E}_n$, of DDH distinguishers with coins in $R_n \times P_n$, of
   KDF distinguishers and of cipher adversaries. Suppose that every family $A$ in `AdmA` has uniform
   coins on $R_n$ at every $n$, and that the families $n \mapsto B_b$, $n \mapsto B'_b$ (for both
   bits $b$) and $n \mapsto C_A$ built from $A$ are in `AdmDDH`, `AdmKDF` and `AdmDEM`. Suppose that
   DDH holds against `AdmDDH` (every family in it has negligible DDH advantage,
   `AsymptoticallySecure`), that $H$ is a secure KDF against `AdmKDF` in the sense of
   `KDF.IsSecureGroupKDF` with the trivial seed $()$ at every $n$ and the seeded functions
   $(r, x) \mapsto H_n(x)$, and that every family in `AdmDEM` of adversaries making no encryption
   queries has negligible CPA advantage against $D_n$ (one-time semantic security). Then
   $(\mathcal{E}_n)$ is semantically secure against `AdmA` (`PubCPASecure`): every family in `AdmA`
   has negligible CPA advantage. A function $f : \mathbb{N} \to \mathbb{R}$ is negligible
   (`NegligibleAdv`) when $f \le e$ for some $e : \mathbb{N} \to \mathbb{Q}$ such that for every
   $c \in \mathbb{N}$ there is $N$ with $e(n) \le 1/n^{c}$ for all $n \ge N$.

Efficiency is modelled by the admissible classes, and the reductions are explicit.

Source: derived here from `KEM.pubCpaAdvantage_hybrid_le`, after [D. Boneh and V. Shoup, *A
Graduate Course in Applied Cryptography*][boneh2023graduate] (not read; unverified). -/
theorem semanticallySecure {G : ℕ → Type*} [∀ n, CommGroup (G n)] [∀ n, Fintype (G n)]
    {q ℓ : ℕ → ℕ} [∀ n, NeZero (q n)] {g : (n : ℕ) → G n} (hg : ∀ n, g n ^ q n = 1)
    (H : (n : ℕ) → G n → (Fin (ℓ n) → Bool)) {M C R Rho : ℕ → Type*} [∀ n, Nonempty (M n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, Fintype (Rho n)] [∀ n, Nonempty (Rho n)]
    {D : (n : ℕ) → SymmEncScheme (M n) (Fin (ℓ n) → Bool) (C n)}
    (hgen : ∀ n, (D n).gen = uniformOfFintype (Fin (ℓ n) → Bool))
    {encR : (n : ℕ) → (Fin (ℓ n) → Bool) → M n → Rho n → C n}
    (hD : ∀ n k m, (D n).enc k m = (uniformOfFintype (Rho n)).map (encR n k m)) :
    (∀ n (A : PubCPAAdversary (M n) (G n) (G n × C n) (R n)),
      A.coins = uniformOfFintype (R n) →
        (demReduction (dhKEM (q n) (g n) (H n)) A).QueryBounded 0 ∧ ∃ b b' : Bool,
        advantage (pubCpaExp (hybrid (dhKEM (q n) (g n) (H n)) (D n)) A true)
            (pubCpaExp (hybrid (dhKEM (q n) (g n) (H n)) (D n)) A false) ≤
          2 * ddhAdvantage (q n) (g n) (DHSecurity.kdfDist (H n)
              (kemReduction (encR n) (uniformOfFintype (Rho n)) A b).guess) +
            2 * groupKDFAdvantage (q n) (g n) (H n) (kdfDistinguisher (q n) (g n)
              (kemReduction (encR n) (uniformOfFintype (Rho n)) A b').guess) +
            advantage (cpaExp (D n) (demReduction (dhKEM (q n) (g n) (H n)) A) true)
              (cpaExp (D n) (demReduction (dhKEM (q n) (g n) (H n)) A) false)) ∧
    ∀ (AdmA : ((n : ℕ) → PubCPAAdversary (M n) (G n) (G n × C n) (R n)) → Prop)
      (AdmDDH : ((n : ℕ) → G n → G n → G n → R n × Rho n → Bool) → Prop)
      (AdmKDF : ((n : ℕ) → Unit × (Fin (ℓ n) → Bool) → PMF Bool) → Prop)
      (AdmDEM : ((n : ℕ) → CPAAdversary (M n) (C n) (G n × G n × R n)) → Prop),
      (∀ A, AdmA A → ∀ n, (A n).coins = uniformOfFintype (R n)) →
      (∀ A, AdmA A → ∀ b, AdmDDH fun n => DHSecurity.kdfDist (H n)
        (kemReduction (encR n) (uniformOfFintype (Rho n)) (A n) b).guess) →
      (∀ A, AdmA A → ∀ b, AdmKDF fun n => kdfDistinguisher (q n) (g n)
        (kemReduction (encR n) (uniformOfFintype (Rho n)) (A n) b).guess) →
      (∀ A, AdmA A → AdmDEM fun n => demReduction (dhKEM (q n) (g n) (H n)) (A n)) →
      AsymptoticallySecure (fun n Dist => ddhAdvantage (q n) (g n) Dist) AdmDDH →
      KDF.IsSecureGroupKDF q ℓ g (fun _ => PMF.pure ()) (fun n _ => H n) AdmKDF →
      AsymptoticallySecure (fun n B => cpaAdvantage (D n) B)
        (fun B => AdmDEM B ∧ ∀ n, (B n).QueryBounded 0) →
      PubCPASecure (fun n => hybrid (dhKEM (q n) (g n) (H n)) (D n)) R AdmA := by
  refine ⟨fun n A hA => ⟨demReduction_queryBounded _ A, ?_⟩,
    fun AdmA AdmDDH AdmKDF AdmDEM hcoins hredDDH hredKDF hredDEM hDDH hKDF hDEM A hAdm => ?_⟩
  · have h := advantage_pubCpaExp_hybrid_dhKEM_le (g n) (hg n) (H n) (hgen n) (hD n) A hA
    obtain ⟨b, hb⟩ : ∃ b : Bool,
        ddhAdvantage (q n) (g n) (DHSecurity.kdfDist (H n)
            (kemReduction (encR n) (uniformOfFintype (Rho n)) A true).guess) +
          ddhAdvantage (q n) (g n) (DHSecurity.kdfDist (H n)
            (kemReduction (encR n) (uniformOfFintype (Rho n)) A false).guess) ≤
          2 * ddhAdvantage (q n) (g n) (DHSecurity.kdfDist (H n)
            (kemReduction (encR n) (uniformOfFintype (Rho n)) A b).guess) := by
      rcases le_total
        (ddhAdvantage (q n) (g n) (DHSecurity.kdfDist (H n)
          (kemReduction (encR n) (uniformOfFintype (Rho n)) A true).guess))
        (ddhAdvantage (q n) (g n) (DHSecurity.kdfDist (H n)
          (kemReduction (encR n) (uniformOfFintype (Rho n)) A false).guess)) with hle | hle
      · exact ⟨false, by linarith⟩
      · exact ⟨true, by linarith⟩
    obtain ⟨b', hb'⟩ : ∃ b' : Bool,
        groupKDFAdvantage (q n) (g n) (H n) (kdfDistinguisher (q n) (g n)
            (kemReduction (encR n) (uniformOfFintype (Rho n)) A true).guess) +
          groupKDFAdvantage (q n) (g n) (H n) (kdfDistinguisher (q n) (g n)
            (kemReduction (encR n) (uniformOfFintype (Rho n)) A false).guess) ≤
          2 * groupKDFAdvantage (q n) (g n) (H n) (kdfDistinguisher (q n) (g n)
            (kemReduction (encR n) (uniformOfFintype (Rho n)) A b').guess) := by
      rcases le_total
        (groupKDFAdvantage (q n) (g n) (H n) (kdfDistinguisher (q n) (g n)
          (kemReduction (encR n) (uniformOfFintype (Rho n)) A true).guess))
        (groupKDFAdvantage (q n) (g n) (H n) (kdfDistinguisher (q n) (g n)
          (kemReduction (encR n) (uniformOfFintype (Rho n)) A false).guess)) with hle | hle
      · exact ⟨false, by linarith⟩
      · exact ⟨true, by linarith⟩
    exact ⟨b, b', by linarith⟩
  · have hddh := fun b => hDDH _ (hredDDH A hAdm b)
    have hkdf := fun b => negligibleAdv_groupKDFAdvantage hKDF (hredKDF A hAdm b)
    have hdem := hDEM _ ⟨hredDEM A hAdm, fun n => demReduction_queryBounded _ (A n)⟩
    refine (((((hddh true).add (hddh false)).add (hkdf true)).add (hkdf false)).add hdem).mono
      fun n => ?_
    have h := advantage_pubCpaExp_hybrid_dhKEM_le (g n) (hg n) (H n) (hgen n) (hD n) (A n)
      (hcoins A hAdm n)
    have h0 : ∀ b, 0 ≤ ddhAdvantage (q n) (g n) (DHSecurity.kdfDist (H n)
        (kemReduction (encR n) (uniformOfFintype (Rho n)) (A n) b).guess) :=
      fun _ => abs_nonneg _
    have h1 : ∀ b, 0 ≤ groupKDFAdvantage (q n) (g n) (H n) (kdfDistinguisher (q n) (g n)
        (kemReduction (encR n) (uniformOfFintype (Rho n)) (A n) b).guess) :=
      fun _ => advantage_nonneg _ _
    simp only [Pi.add_apply, pubCpaAdvantage_eq, cpaAdvantage_eq]
    linarith [h0 true, h0 false, h1 true, h1 false]

end Cslib.Crypto.PublicKey.ElGamal.Hashed

end
