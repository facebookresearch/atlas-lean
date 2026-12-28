/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.Sigma
public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# The generic linear Sigma protocol

For a prime `q`, a finite `ZMod q`-vector space `V`, and a `ZMod q`-vector space `W` with
decidable equality, `linearSigma` takes a linear map `ψ y : V →ₗ[ZMod q] W` and a target
`target y : W` for each public statement `y`. The witness relation is `ψ y x = target y`, and
the three moves use `ψ y r`, `c`, and `r + c • x` for coins `r : V` and challenge `c : ZMod q`.
The verifier checks `ψ y z = t + c • target y`. The honest sampling convention is the one of
`SigmaProtocol.transcript`: uniform coins and an independent uniform challenge.

With prime-order groups written additively as `ZMod q`-vector spaces, the Schnorr map is
`x ↦ x • g`, the Okamoto map is `(x₁, x₂) ↦ x₁ • g + x₂ • h`, and the Chaum–Pedersen map is
`x ↦ (x • g, x • h)`. In the multiplicative notation of `Schnorr.sigma`, the Schnorr verifier
moves the challenge term to the left as an inverse. These are choices of the linear map, not
additional protocol definitions.

`linearSigma_complete_specialSound_specialHVZK` shows that the protocol is complete, special
sound with the extractor `(c - c')⁻¹ • (z - z')`, and perfectly special honest-verifier zero
knowledge with the simulator `linearSigmaSim ψ target id`, which answers with a uniform response
`z` and the commitment `ψ y z - c • target y`; every output of the simulator is an accepting
conversation. For a finite target space, the theorem also covers nonces drawn from fair coins:
`linearSigmaSampled ψ target s` uses the nonce `s b` for coins `b`, and when `s` sends uniform
coins to within statistical distance `ε` of uniform, the honest and simulated conversations are
within statistical distance `2ε` for each challenge, and the protocol is statistically
honest-verifier zero knowledge with error `2ε`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§19.5.3, equations
  (19.13)–(19.14), Figure 19.8 and Theorem 19.11, pp. 778–779)][boneh2023graduate]. The book
  works with group equations and permits a subset of `ZMod q` as the challenge space; here the
  maps are given directly as linear maps, and the challenge space is all of `ZMod q`. The book
  states Theorem 19.11 and leaves its proof as an exercise.
-/

@[expose] public section

namespace Cslib.Crypto.Identification

variable {q : ℕ} {Y V W : Type*}
  [AddCommGroup V] [Module (ZMod q) V] [AddCommGroup W] [Module (ZMod q) W] [DecidableEq W]

/-- **The generic linear Sigma protocol.** Let `q` be prime, `V` a finite `ZMod q`-vector space,
`W` a `ZMod q`-vector space with decidable equality, and `Y` a type of statements. Given a linear
map `ψ y` and a target `target y` for each `y : Y`, a witness `x : V` satisfies
`ψ y x = target y`. For coins `r : V` and challenge `c : ZMod q`, the commitment is `t = ψ y r`
and the response is `z = r + c • x`. The verifier accepts exactly when
`ψ y z = t + c • target y`. When sampled by `SigmaProtocol.transcript`, the coins and challenge
are independently uniform on `V` and the whole of `ZMod q`. This is the vector-space version of
Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, §19.5.3, Figure 19.8. -/
def linearSigma [Fact q.Prime] [Fintype V] (ψ : Y → V →ₗ[ZMod q] W) (target : Y → W) :
    SigmaProtocol Y V V W (ZMod q) V where
  Rel y x := ψ y x = target y
  commit y _ r := ψ y r
  respond _ x r c := r + c • x
  verify y t c z := decide (ψ y z = t + c • target y)

variable [Fact q.Prime] [Fintype V] (ψ : Y → V →ₗ[ZMod q] W) (target : Y → W)

/-- **Witness criterion for the linear Sigma protocol.** For `q` prime, finite witness space `V`,
and target space `W` with decidable equality, both over `ZMod q`, a vector `x` is a witness for
`y` in `linearSigma ψ target` exactly when `ψ y x = target y`. -/
theorem linearSigma_rel_iff (y : Y) (x : V) :
    (linearSigma ψ target).Rel y x ↔ ψ y x = target y :=
  Iff.rfl

/-- **Commitment in the linear Sigma protocol.** For `q` prime, finite witness space `V`, and
target space `W` with decidable equality, both over `ZMod q`, the commitment for statement `y`,
witness `x` and coins `r` in `linearSigma ψ target` is `ψ y r`. -/
theorem linearSigma_commit (y : Y) (x r : V) :
    (linearSigma ψ target).commit y x r = ψ y r :=
  rfl

/-- **Response in the linear Sigma protocol.** For `q` prime, finite witness space `V`, and
target space `W` with decidable equality, both over `ZMod q`, the response in
`linearSigma ψ target` for witness `x`, coins `r` and challenge `c` is `r + c • x` for any
statement `y`. -/
theorem linearSigma_respond (y : Y) (x r : V) (c : ZMod q) :
    (linearSigma ψ target).respond y x r c = r + c • x :=
  rfl

/-- **Verifier in the linear Sigma protocol.** For `q` prime, finite witness space `V`, and
 target space `W` with decidable equality, both over `ZMod q`, the verifier of
`linearSigma ψ target` accepts `(t, c, z)` for statement `y` exactly when
`ψ y z = t + c • target y`. -/
theorem linearSigma_verify_eq_true_iff (y : Y) (t : W) (c : ZMod q) (z : V) :
    (linearSigma ψ target).verify y t c z = true ↔ ψ y z = t + c • target y :=
  decide_eq_true_iff

/-! ### Nonces from a sampler, and the simulator -/

section Sampled

variable {K : Type*}

/-- **The linear Sigma protocol with sampled nonces.** Let $q$ be a prime, $V$ a finite
$\mathbb Z_q$-vector space, $W$ a $\mathbb Z_q$-vector space with decidable equality, $Y$ a type
of statements, and for each $y \in Y$ let $\psi_y : V \to W$ be linear and $u_y \in W$.
Let $K$ be a type of prover coins and $s : K \to V$. The protocol has the relation
$\psi_y(x) = u_y$ and the verifier of the linear Sigma protocol, which accepts $(t,c,z)$ for $y$
exactly when $\psi_y(z) = t + c\,u_y$. Its prover, on a statement $y$, a witness $x$, coins $b$
and a challenge $c \in \mathbb Z_q$, commits to $\psi_y(s(b))$ and responds with $s(b) + c\,x$.
With $K = \{0,1\}^N$, the nonces come from $N$ fair coins.

Source: the generic linear protocol of [D. Boneh and V. Shoup, *A Graduate Course in Applied
Cryptography* (§19.5.3, Figure 19.8, p. 779)][boneh2023graduate], whose prover draws its nonce
uniformly; the nonce $s(b)$ computed from coins $b$ is derived here. -/
def linearSigmaSampled (s : K → V) : SigmaProtocol Y V K W (ZMod q) V where
  Rel := (linearSigma ψ target).Rel
  commit y x b := (linearSigma ψ target).commit y x (s b)
  respond y x b c := (linearSigma ψ target).respond y x (s b) c
  verify := (linearSigma ψ target).verify

variable [Fintype K] [Nonempty K]

/-- **The simulator of the linear Sigma protocol, with sampled responses.** Let $q$ be a prime,
$V$ and $W$ vector spaces over $\mathbb Z_q$, $Y$ a type of statements, and for each $y \in Y$ let
$\psi_y : V \to W$ be linear and $u_y \in W$. Let $K$ be a finite nonempty
type of coins and $s : K \to V$. On a statement $y$ and a challenge $c \in \mathbb Z_q$, the
simulator draws uniform coins $b \in K$ and outputs the commitment $\psi_y(s(b)) - c\,u_y$ and the
response $s(b)$. It never sees a witness. With $K = V$ and $s$ the identity, the response is
uniform on $V$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§19.4, Example 19.3,
p. 774)][boneh2023graduate] gives this simulator for Schnorr's protocol, with a uniform response;
the form for any linear map, and with responses $s(b)$ computed from coins $b$, is derived here. -/
noncomputable def linearSigmaSim (s : K → V) (y : Y) (c : ZMod q) : PMF (W × V) :=
  (Cslib.Probability.PMF.uniformOfFintype K).map fun b => (ψ y (s b) - c • target y, s b)

end Sampled

/-! ### Completeness, special soundness and special HVZK -/

section Properties

open Cslib.Probability.PMF Cslib.Crypto.Framework
open scoped Cslib.Probability.PMF

-- Completeness: `ψ y (r + c • x) = ψ y r + c • target y` when `ψ y x = target y`.
private theorem linearSigma_complete : (linearSigma ψ target).Complete := by
  intro y x hx r c
  rw [linearSigma_verify_eq_true_iff, linearSigma_commit, linearSigma_respond, map_add,
    LinearMap.map_smul, (linearSigma_rel_iff ψ target y x).1 hx]

-- Special soundness: subtracting the two verification equations gives
-- `ψ y (z - z') = (c - c') • target y`.
private theorem linearSigma_specialSound :
    (linearSigma ψ target).SpecialSound fun _ _ c z c' z' => (c - c')⁻¹ • (z - z') := by
  intro y t c z c' z' hcc h₁ h₂
  rw [linearSigma_verify_eq_true_iff] at h₁ h₂
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr hcc
  rw [linearSigma_rel_iff, LinearMap.map_smul, map_sub, h₁, h₂,
    show t + c • target y - (t + c' • target y) = (c - c') • target y by rw [sub_smul]; abel,
    smul_smul, inv_mul_cancel₀ hd, one_smul]

-- For a witness `x` and a challenge `c`, the honest map `r ↦ (ψ y r, r + c • x)` is the
-- simulator's map `z ↦ (ψ y z - c • target y, z)` after the shift `r ↦ r + c • x`.
omit [DecidableEq W] [Fintype V] in
private theorem honest_eq_sim_comp {y : Y} {x : V} (hx : ψ y x = target y) (c : ZMod q) :
    (fun r : V => (ψ y r, r + c • x)) =
      (fun z : V => (ψ y z - c • target y, z)) ∘ Equiv.addRight (c • x) := by
  funext r
  simp only [Function.comp, Equiv.coe_addRight, map_add, LinearMap.map_smul, hx,
    add_sub_cancel_right]

-- Perfect special HVZK, with uniform nonces.
omit [DecidableEq W] in
private theorem map_honest_eq_map_sim {y : Y} {x : V} (hx : ψ y x = target y) (c : ZMod q) :
    (uniformOfFintype V).map (fun r : V => (ψ y r, r + c • x)) =
      (uniformOfFintype V).map fun z : V => (ψ y z - c • target y, z) := by
  rw [honest_eq_sim_comp ψ target hx c, ← PMF.map_comp, uniformOfFintype_map_equiv]

private theorem linearSigma_specialHVZK :
    (linearSigma ψ target).SpecialHVZK (linearSigmaSim ψ target id) := by
  intro y x hx c
  exact map_honest_eq_map_sim ψ target ((linearSigma_rel_iff ψ target y x).1 hx) c

-- Every output of the simulator is an accepting conversation, whatever the statement.
private theorem verify_of_mem_support_linearSigmaSim {K : Type*} [Fintype K] [Nonempty K]
    (s : K → V) (y : Y) (c : ZMod q) {az : W × V}
    (haz : az ∈ (linearSigmaSim ψ target s y c).support) :
    (linearSigma ψ target).verify y az.1 c az.2 = true := by
  rw [linearSigmaSim, PMF.support_map] at haz
  obtain ⟨b, -, rfl⟩ := haz
  rw [linearSigma_verify_eq_true_iff, sub_add_cancel]

-- Statistical special HVZK with sampled nonces, for one challenge: the honest and the simulated
-- conversations are the images under two maps of the sampled nonce, and the two maps have the
-- same image of a uniform nonce.
private theorem dist_challengeTranscript_le [Fintype W] {K : Type*} [Fintype K] [Nonempty K]
    (s : K → V)
    {ε : ℝ} (hs : dist ((uniformOfFintype K).map s) (uniformOfFintype V) ≤ ε) {y : Y} {x : V}
    (hx : (linearSigma ψ target).Rel y x) (c : ZMod q) :
    dist ((linearSigmaSampled ψ target s).challengeTranscript y x c)
      (linearSigmaSim ψ target s y c) ≤ 2 * ε := by
  have hx' := (linearSigma_rel_iff ψ target y x).1 hx
  have h₁ : (linearSigmaSampled ψ target s).challengeTranscript y x c =
      ((uniformOfFintype K).map s).map fun r : V => (ψ y r, r + c • x) := by
    rw [SigmaProtocol.challengeTranscript, PMF.map_comp]
    rfl
  have h₂ : linearSigmaSim ψ target s y c =
      ((uniformOfFintype K).map s).map fun z : V => (ψ y z - c • target y, z) := by
    rw [linearSigmaSim, PMF.map_comp]
    rfl
  rw [h₁, h₂]
  calc _ ≤ dist (((uniformOfFintype K).map s).map fun r : V => (ψ y r, r + c • x))
          ((uniformOfFintype V).map fun r : V => (ψ y r, r + c • x)) +
        dist ((uniformOfFintype V).map fun r : V => (ψ y r, r + c • x))
          (((uniformOfFintype K).map s).map fun z : V => (ψ y z - c • target y, z)) :=
        dist_triangle _ _ _
    _ ≤ ε + ε := by
        gcongr
        · exact (dist_map_le _ _ _).trans hs
        · rw [map_honest_eq_map_sim ψ target hx' c, dist_comm]
          exact (dist_map_le _ _ _).trans hs
    _ = 2 * ε := by ring

-- Statistical HVZK with sampled nonces: the honest transcripts and the uniform-challenge
-- simulation are the images of the sampled pair (nonce, challenge) under two maps that agree on
-- a uniform pair.
private theorem statHVZK_linearSigmaSampled [Finite W] {K : Type*} [Fintype K] [Nonempty K]
    (s : K → V) {ε : ℝ} (hs : dist ((uniformOfFintype K).map s) (uniformOfFintype V) ≤ ε) :
    (linearSigmaSampled ψ target s).StatHVZK
      (SigmaProtocol.uniformChallengeSim (linearSigmaSim ψ target s)) (2 * ε) := by
  have := Fintype.ofFinite W
  intro y x hx D
  have hx' := (linearSigma_rel_iff ψ target y x).1 hx
  refine (advantage_map_le_dist _ _ D).trans ?_
  let F : V × ZMod q → W × ZMod q × V := fun rc => (ψ y rc.1, rc.2, rc.1 + rc.2 • x)
  let H : V × ZMod q → W × ZMod q × V := fun zc => (ψ y zc.1 - zc.2 • target y, zc.2, zc.1)
  let Q : PMF (V × ZMod q) := (uniformOfFintype (K × ZMod q)).map (Prod.map s id)
  have hT : (linearSigmaSampled ψ target s).transcript y x = Q.map F := by
    rw [SigmaProtocol.transcript, PMF.map_comp]
    rfl
  have hS : SigmaProtocol.uniformChallengeSim (linearSigmaSim ψ target s) y = Q.map H := by
    simp only [Q, SigmaProtocol.uniformChallengeSim, linearSigmaSim, PMF.map_comp,
      ← uniformOfFintype_map_equiv (Equiv.prodComm (ZMod q) K), ← uniformOfFintype_prod,
      PMF.map_bind]
    rfl
  let e : V × ZMod q ≃ V × ZMod q :=
    { toFun := fun rc => (rc.1 + rc.2 • x, rc.2)
      invFun := fun zc => (zc.1 - zc.2 • x, zc.2)
      left_inv := fun rc => by simp
      right_inv := fun zc => by simp }
  have hU : (uniformOfFintype (V × ZMod q)).map F = (uniformOfFintype (V × ZMod q)).map H := by
    have hFH : F = H ∘ e := by
      funext rc
      simp only [F, H, e, Function.comp, Equiv.coe_fn_mk, map_add, LinearMap.map_smul, hx',
        add_sub_cancel_right]
    rw [hFH, ← PMF.map_comp, uniformOfFintype_map_equiv]
  have hQ : dist Q (uniformOfFintype (V × ZMod q)) ≤ ε := by
    have h₁ : Q = ((uniformOfFintype K).map s).bind fun r =>
        (uniformOfFintype (ZMod q)).map fun c => (r, c) := by
      simp only [Q, ← uniformOfFintype_prod, PMF.map_bind, PMF.map_comp, PMF.bind_map]
      rfl
    rw [h₁, ← uniformOfFintype_prod]
    exact (dist_bind_le _ _ _).trans hs
  rw [hT, hS]
  calc _ ≤ dist (Q.map F) ((uniformOfFintype (V × ZMod q)).map F) +
        dist ((uniformOfFintype (V × ZMod q)).map F) (Q.map H) := dist_triangle _ _ _
    _ ≤ ε + ε := by
        gcongr
        · exact (dist_map_le _ _ _).trans hQ
        · rw [hU, dist_comm]
          exact (dist_map_le _ _ _).trans hQ
    _ = 2 * ε := by ring

/-- **Linear Sigma protocols are complete, special sound and special HVZK.** Let $q$ be a prime,
$V$ a finite $\mathbb Z_q$-vector space, $W$ a $\mathbb Z_q$-vector space with decidable
equality, and $Y$ a type of statements, and for each $y\in Y$ let $\psi_y : V\to W$ be linear
and $u_y\in W$ (`ψ y` and `target y`). For instance $V=\mathbb Z_q^k$, and $W=G^l$ for a group
$G$ of prime order $q$ written additively, where the verifier's check
$\psi_y(z)=t+c\cdot u_y$ reads $\psi(z)=t\,u^c$. The linear Sigma protocol `linearSigma ψ target`
is complete; it is special sound with the extractor that sends two accepting conversations
$(t,c,z)$ and $(t,c',z')$ with $c\ne c'$ to $(c-c')^{-1}(z-z')$; and it is perfectly special
honest-verifier zero knowledge with the simulator `linearSigmaSim ψ target id`, which on a
statement $y$ and a challenge $c$ draws a uniform $z\in V$ and outputs the commitment
$\psi_y(z)-c\cdot u_y$ and the response $z$. For every statement and challenge, every output of
this simulator is an accepting conversation.

Moreover, suppose that $W$ is finite, and let $s:\{0,1\}^N\to V$ send $N$ fair coins to nonces
within statistical distance $\varepsilon$ of uniform on $V$. Let `linearSigmaSampled ψ target s`
be the protocol with the nonce $s(b)$ for coins $b$, and let `linearSigmaSim ψ target s` answer
with $s(b)$ for uniform coins $b$. Then for every statement, every witness of it and every
challenge, the honest commitment–response pair is within statistical distance $2\varepsilon$ of
the simulated one, and the protocol is statistically honest-verifier zero knowledge with error
$2\varepsilon$ for the simulator that draws a uniform challenge and runs
`linearSigmaSim ψ target s` on it. For $\varepsilon=2^{-n}$ the error is $2\cdot 2^{-n}$.

Boneh and Shoup state the first paragraph for systems of group equations and leave its proof as
an exercise, after giving the extractor and the simulator for Schnorr's protocol; the statement
for nonces from fair coins is derived here.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§19.4,
Examples 19.2 and 19.3, pp. 773–774; §19.5.3, Figure 19.8 and Theorem 19.11,
p. 779)][boneh2023graduate]. -/
theorem linearSigma_complete_specialSound_specialHVZK :
    (linearSigma ψ target).Complete ∧
      (linearSigma ψ target).SpecialSound (fun _ _ c z c' z' => (c - c')⁻¹ • (z - z')) ∧
      (linearSigma ψ target).SpecialHVZK (linearSigmaSim ψ target id) ∧
      (∀ y c, ∀ az ∈ (linearSigmaSim ψ target id y c).support,
        (linearSigma ψ target).verify y az.1 c az.2 = true) ∧
      ∀ [Fintype W] (N : ℕ) (s : (Fin N → Bool) → V) (ε : ℝ),
        dist ((uniformOfFintype (Fin N → Bool)).map s) (uniformOfFintype V) ≤ ε →
        (∀ y x, (linearSigma ψ target).Rel y x → ∀ c,
          dist ((linearSigmaSampled ψ target s).challengeTranscript y x c)
            (linearSigmaSim ψ target s y c) ≤ 2 * ε) ∧
        (linearSigmaSampled ψ target s).StatHVZK
          (SigmaProtocol.uniformChallengeSim (linearSigmaSim ψ target s)) (2 * ε) :=
  ⟨linearSigma_complete ψ target, linearSigma_specialSound ψ target,
    linearSigma_specialHVZK ψ target,
    fun y c _ haz => verify_of_mem_support_linearSigmaSim ψ target id y c haz,
    fun _ s _ hs => ⟨fun _ _ hx c => dist_challengeTranscript_le ψ target s hs hx c,
      statHVZK_linearSigmaSampled ψ target s hs⟩⟩

end Properties

end Cslib.Crypto.Identification
