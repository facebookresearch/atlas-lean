/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import CSLibExt.Crypto.Signatures.UOV.OilVinegar
import Mathlib.Tactic.NormNum

/-! # Rescaling attacks on preimage games for homogeneous maps

* `Cslib.Crypto.Preimage.chosenTargetGame`: the preimage game in which the adversary may request a
  preimage of one target of its choice and must invert a challenge target that it did not request.
* `Cslib.Crypto.Preimage.rescalingAdversary`: for a unit `a` of a field, the adversary that
  requests a preimage `x'` of `(a ^ 2)⁻¹ • y` for the challenge `y` and outputs `a • x'`.
* `Cslib.Crypto.Preimage.rescaling_attack`: for a finite field with at least `4` elements and a
  scheme whose signing outputs only preimages under a verification map that is homogeneous of
  degree `2` on its keys, some unit `a` satisfies `a ≠ 1` and `a ≠ -1`; for every such `a` the
  rescaling adversary wins with probability `1` when every challenge target is nonzero; and the
  public maps of UOV key generation are homogeneous of degree `2`.

Conventions: as in the multi-target and one-more preimage games, a map with a trapdoor is a
`Cslib.Crypto.Framework.SigScheme` whose messages are targets and whose signatures are preimages,
and signing answers a preimage request.
-/

public section

namespace Cslib.Crypto.Preimage

open Framework

/-- **Preimage game with one chosen-target request.** Let a map with a trapdoor be given as a
signature scheme whose messages are targets and whose signatures are preimages: key generation
produces a key pair $(pk, sk)$, signing a target $t$ with $sk$ answers a request for a preimage of
$t$, and verification with $pk$ checks a candidate preimage. Let $D$ be a distribution of
challenge targets and $\rho$ a distribution of random coins. The game draws $(pk, sk)$, a
challenge target $y$ from $D$ and coins $r$ from $\rho$, independently, and runs the adversary
on $pk$, $y$ and $r$. The adversary may request a preimage of at most one target, which it chooses
from $pk$, $y$ and $r$, and outputs a candidate preimage $x$. The game outputs $1$ when $x$
verifies as a preimage of $y$ and $y$ was not requested. Unlike the one-more preimage game, which
counts the solved challenge targets against the requests, this game only asks that the challenge
target itself was not requested.

Source: as defined on the repository page [Rescaling attacks separate preimage-security notions
for homogeneous maps](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/post-quantum-signatures/uov-signatures/homogeneous-map-rescaling-attacks.md),
which gives no full reference for its first source and credits Ward Beullens et al., *UOV:
Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*, Version 3.0,
2026 (not read; unverified), and [Haruhisa Kosuge and Keita Xagawa, *Probabilistic Hash-and-Sign
with Retry in the Quantum Random Oracle Model*][kosuge2022probabilistic] (not read; unverified). -/
noncomputable def chosenTargetGame {M PK SK S R : Type*} [DecidableEq M]
    (sg : SigScheme M PK SK S) (targets : PMF M) (coins : PMF R)
    (A : PK → M → R → {c : OracleComp M S S // FreeM.IsQueryBounded 1 c}) : PMF Bool :=
  sg.gen.bind fun kp => targets.bind fun y => coins.bind fun r =>
    (OracleComp.evalLog (sg.sign kp.2) (A kp.1 y r).1).map fun p =>
      sg.verify kp.1 y p.1 && decide (y ∉ p.2.map Prod.fst)

theorem chosenTargetGame_eq {M PK SK S R : Type*} [DecidableEq M]
    (sg : SigScheme M PK SK S) (targets : PMF M) (coins : PMF R)
    (A : PK → M → R → {c : OracleComp M S S // FreeM.IsQueryBounded 1 c}) :
    chosenTargetGame sg targets coins A =
      sg.gen.bind fun kp => targets.bind fun y => coins.bind fun r =>
        (OracleComp.evalLog (sg.sign kp.2) (A kp.1 y r).1).map fun p =>
          sg.verify kp.1 y p.1 && decide (y ∉ p.2.map Prod.fst) := by
  unfold chosenTargetGame
  rfl

/-- **Rescaling adversary.** Let $F$ be a field, let $E$ and $W$ be vector spaces over $F$ of
preimages and of targets, and let $a$ be a nonzero element of $F$, taken as a unit of $F$. On a
public key, a challenge target $y \in W$ and any coins, the rescaling adversary requests a
preimage $x' \in E$ of the target $a^{-2} y$ and outputs $a x'$. It makes exactly one request
and uses neither the public key nor the coins.

Source: as defined on the repository page [Rescaling attacks separate preimage-security notions
for homogeneous maps](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/post-quantum-signatures/uov-signatures/homogeneous-map-rescaling-attacks.md),
which gives no full reference for its first source and credits Ward Beullens et al., *UOV:
Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*, Version 3.0,
2026 (not read; unverified), and [Haruhisa Kosuge and Keita Xagawa, *Probabilistic Hash-and-Sign
with Retry in the Quantum Random Oracle Model*][kosuge2022probabilistic] (not read; unverified). -/
def rescalingAdversary {F E W PK R : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup W] [Module F W] (a : Fˣ) :
    PK → W → R → {c : OracleComp W E E // FreeM.IsQueryBounded 1 c} :=
  fun _ y _ => ⟨OracleComp.query ((((a ^ 2)⁻¹ : Fˣ) : F) • y) fun x =>
      OracleComp.done ((a : F) • x),
    FreeM.isQueryBounded_liftBind fun _ => FreeM.isQueryBounded_pure 0 _⟩

theorem rescalingAdversary_apply {F E W PK R : Type*} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup W] [Module F W] (a : Fˣ) (pk : PK) (y : W) (r : R) :
    (rescalingAdversary (E := E) a pk y r).1 =
      OracleComp.query ((((a ^ 2)⁻¹ : Fˣ) : F) • y) fun x => OracleComp.done ((a : F) • x) := by
  unfold rescalingAdversary
  rfl

/-! ### The attack -/

variable {F E W PK SK : Type*}

-- A game that outputs only `1` is won with probability `1`.
private theorem winProb_eq_one_of_forall {G : PMF Bool} (h : ∀ b ∈ G.support, b = true) :
    winProb G = 1 := by
  have hs : G.support = {true} := by
    ext b
    refine ⟨h b, fun hb => ?_⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    obtain ⟨b', hb'⟩ := G.support_nonempty
    exact h b' hb' ▸ hb'
  rw [winProb, (PMF.apply_eq_one_iff G true).2 hs, ENNReal.toReal_one]

-- A field with at least `4` elements has a unit other than `1` and `-1`.
private theorem exists_unit_ne_one_ne_neg_one [Field F] [Fintype F]
    (hF : 4 ≤ Fintype.card F) : ∃ a : Fˣ, (a : F) ≠ 1 ∧ (a : F) ≠ -1 := by
  classical
  have h : ({0, 1, -1} : Finset F).card < (Finset.univ : Finset F).card :=
    calc ({0, 1, -1} : Finset F).card ≤ 3 := Finset.card_le_three
      _ < 4 := by norm_num
      _ ≤ (Finset.univ : Finset F).card := by rw [Finset.card_univ]; exact hF
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨Units.mk0 a ha.1, ha.2.1, ha.2.2⟩

-- For a unit `a ≠ ±1`, the requested target `a⁻² y` differs from a nonzero challenge `y`.
private theorem inv_sq_smul_ne [Field F] [AddCommGroup W] [Module F W] {a : Fˣ}
    (ha1 : (a : F) ≠ 1) (ha2 : (a : F) ≠ -1) {y : W} (hy : y ≠ 0) :
    (((a ^ 2)⁻¹ : Fˣ) : F) • y ≠ y := by
  intro h
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h
  have hsq : ((a : F) ^ 2)⁻¹ - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, inv_eq_one]
    exact sq_ne_one_iff.2 ⟨ha1, ha2⟩
  have h0 : (((a : F) ^ 2)⁻¹ - 1) • y = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact hy ((smul_eq_zero.mp h0).resolve_left hsq)

/-- **Rescaling attacks separate preimage-security notions for homogeneous maps.** Let $F$ be a
field with at least $4$ elements, finite as on the repository page on oil-and-vinegar maps that
this page depends on, and let $E$ and $W$ be vector spaces over $F$, such as $F^n$ and $F^o$.
Take a signature scheme whose messages are targets in $W$ and whose signatures are preimages in
$E$, with a map $P_{pk} : E \to W$ for each public key $pk$, such that a candidate $x$ verifies
for a target $y$ exactly when $P_{pk}(x) = y$, and signing a target with the secret key of a key
pair of the scheme outputs only preimages of that target. Suppose that
$P_{pk}$ is homogeneous of degree $2$ for every key pair $(pk, sk)$ of the scheme:
$P_{pk}(c x) = c^2 P_{pk}(x)$ for all $c \in F$ and $x \in E$. In the game where the adversary may
request a preimage of one target of its choice and must then invert a fresh challenge target $y$
that it did not request:

1. some nonzero $a \in F$ satisfies $a \ne 1$ and $a \ne -1$;
2. one request suffices: for each such $a$, whatever the distributions of the challenge target
   and of the coins, provided every challenge target is nonzero, the adversary that requests a
   preimage $x'$ of $a^{-2} y$ and outputs $a x'$ wins with probability $1$;
3. the public maps of UOV are homogeneous of degree $2$: for all $v$ and $o$ and every key pair
   produced by UOV key generation over $F$ with $v$ vinegar and $o$ oil variables, the public map
   $\mathcal{P} : F^{v+o} \to F^o$ satisfies $\mathcal{P}(c x) = c^2 \mathcal{P}(x)$ for all
   $c \in F$ and $x \in F^{v+o}$.

The repository page concludes that, for hash-and-sign signatures on homogeneous maps, as in UOV,
security must be stated with respect to preimages of random-oracle outputs on fresh messages, not
of adversarially chosen targets.

Source: as stated on the repository page [Rescaling attacks separate preimage-security notions
for homogeneous maps](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/post-quantum-signatures/uov-signatures/homogeneous-map-rescaling-attacks.md),
which gives no full reference for its first source and credits Ward Beullens et al., *UOV:
Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*, Version 3.0,
2026 (not read; unverified), and [Haruhisa Kosuge and Keita Xagawa, *Probabilistic Hash-and-Sign
with Retry in the Quantum Random Oracle Model*][kosuge2022probabilistic] (not read; unverified). -/
theorem rescaling_attack [Field F] [Fintype F] [DecidableEq F] [AddCommGroup E] [Module F E]
    [AddCommGroup W] [Module F W] [DecidableEq W] (hF : 4 ≤ Fintype.card F)
    (sg : SigScheme W PK SK E) (P : PK → E → W)
    (hverify : ∀ pk y x, sg.verify pk y x = true ↔ P pk x = y) (hcorrect : sg.Correct)
    (hP : ∀ kp ∈ sg.gen.support, ∀ (c : F) (x : E), P kp.1 (c • x) = c ^ 2 • P kp.1 x) :
    (∃ a : Fˣ, (a : F) ≠ 1 ∧ (a : F) ≠ -1) ∧
      (∀ a : Fˣ, (a : F) ≠ 1 → (a : F) ≠ -1 → ∀ (R : Type*) (coins : PMF R) (targets : PMF W),
        (∀ y ∈ targets.support, y ≠ 0) →
          winProb (chosenTargetGame sg targets coins
            (rescalingAdversary (PK := PK) (R := R) a)) = 1) ∧
      ∀ (v o : ℕ), ∀ kp ∈ (Signatures.UOV.keyGen (F := F) (v := v) (o := o)).support,
        ∀ (c : F) (x : Fin v ⊕ Fin o → F), kp.1 (c • x) = c ^ 2 • kp.1 x := by
  refine ⟨exists_unit_ne_one_ne_neg_one hF, ?_, ?_⟩
  · intro a ha1 ha2 R coins targets htargets
    apply winProb_eq_one_of_forall
    intro b hb
    rw [chosenTargetGame_eq] at hb
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hb
    obtain ⟨kp, hkp, y, hy, r, -, p, hp, rfl⟩ := hb
    rw [rescalingAdversary_apply, OracleComp.evalLog_liftBind] at hp
    simp only [OracleComp.evalLog_pure, PMF.pure_map, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hp
    obtain ⟨x', hx', rfl⟩ := hp
    have hx'P : P kp.1 x' = (((a ^ 2)⁻¹ : Fˣ) : F) • y :=
      (hverify _ _ _).1 (hcorrect kp hkp _ x' hx')
    have hver : sg.verify kp.1 y ((a : F) • x') = true := by
      rw [hverify, hP kp hkp, hx'P, smul_smul, ← Units.val_pow_eq_pow_val, Units.mul_inv,
        one_smul]
    have hfresh : y ≠ ((a : F) ^ 2)⁻¹ • y := by
      have h := (inv_sq_smul_ne ha1 ha2 (htargets y hy)).symm
      rwa [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h
    simp [hver, hfresh]
  · intro v o kp hkp c x
    rw [Signatures.UOV.keyGen, PMF.support_map] at hkp
    obtain ⟨sk, -, rfl⟩ := hkp
    funext k
    simp only [Signatures.UOV.publicMap, Signatures.UOV.centralMap, Function.comp_apply,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (sk.1 k).2.1.eval_smul c _

end Cslib.Crypto.Preimage
