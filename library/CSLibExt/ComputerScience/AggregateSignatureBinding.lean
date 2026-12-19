/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HashFunction

/-!
# Aggregate signatures made binding by appending a collision-resistant hash

An aggregate signature scheme combines individual signatures under a public-key vector on a
message vector into one aggregate (`AggregateScheme`, with correctness `AggregateScheme.Correct`).
`appendHash` appends the digest of both vectors under a keyed hash family (the hash key is a
public system parameter) and checks it during verification.

`appendHash_binding_and_unforgeability` preserves correctness under `hcorrect`. Assuming the
hash family is collision resistant against `AdmC` (`hcollision`) and `bindingReduction` maps
every `AdmB` family into `AdmC` (`hbind`), every `AdmB` family has negligible `bindingAdvantage`.
Assuming the original scheme is secure against `AdmU` (`hunforgeable`) and `stripDigest` maps
every `AdmF` family into `AdmU` (`hstrip`), every `AdmF` family has negligible `forgeryAdvantage`.
These classes are arbitrary admissible families. Binding holds because one aggregate valid
for two distinct vector pairs carries one digest equal to the hash of both, which is a
collision. Unforgeability transfers because `stripDigest` resamples the hash key and strips
the digest: a forgery that verifies with the digest check also verifies with the digest stripped.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
  version 0.6, 2023, aggregate-signature binding transform.
-/

@[expose] public section

namespace Cslib.Crypto.AggregateSignatureBinding

open Cslib.Crypto.Framework

/-- Aligned public-key and message vectors, including their common length. -/
abbrev Statement (PK M : Type) := Σ k : ℕ, (Fin k → PK) × (Fin k → M)

/-- Aggregation and vector verification extending the canonical signature scheme. -/
structure AggregateScheme (M PK SK S A : Type) where
  signature : SigScheme M PK SK S
  aggregate : (x : Statement PK M) → (Fin x.1 → S) → PMF A
  verify : Statement PK M → A → Bool

/-- The underlying signature scheme is correct, and individually valid signatures always aggregate
to an accepted aggregate. -/
def AggregateScheme.Correct {M PK SK S A : Type} (Sch : AggregateScheme M PK SK S A) : Prop :=
  Sch.signature.Correct ∧ ∀ x ss,
    (∀ i, Sch.signature.verify (x.2.1 i) (x.2.2 i) (ss i) = true) →
    ∀ a ∈ (Sch.aggregate x ss).support, Sch.verify x a = true

/-- Append the digest of both vectors and require it to match during verification. -/
noncomputable def appendHash {K M PK SK S A D : Type} [DecidableEq D]
    (Sch : AggregateScheme M PK SK S A) (H : HashFamily K (Statement PK M) D) (d : K) :
    AggregateScheme M PK SK S (A × D) where
  signature := Sch.signature
  aggregate x ss := (Sch.aggregate x ss).map fun a => (a, H.hash d x)
  verify x a := Sch.verify x a.1 && decide (H.hash d x = a.2)

/-- A binding adversary outputs one aggregate and two candidate vector pairs. -/
structure BindingAdversary (K PK M A R : Type) where
  coins : PMF R
  run : K → R → A × Statement PK M × Statement PK M

/-- Test the same aggregate against two distinct vector pairs under one public parameter. -/
noncomputable def bindingAdvantage {K M PK SK S A R : Type}
    [DecidableEq (Statement PK M)] (params : PMF K) (Sch : K → AggregateScheme M PK SK S A)
    (Adv : BindingAdversary K PK M A R) : ℝ :=
  winProb (params.bind fun d => Adv.coins.map fun r =>
    let out := Adv.run d r
    decide (out.2.1 ≠ out.2.2 ∧ (Sch d).verify out.2.1 out.1 = true ∧
      (Sch d).verify out.2.2 out.1 = true))

/-- The two vector pairs output by a binding adversary are the collision-finder output. -/
def bindingReduction {K PK M A D R : Type} (Adv : BindingAdversary K PK M (A × D) R) :
    CollisionFinder K (Statement PK M) R where
  coins := Adv.coins
  find d r := (Adv.run d r).2

/-- An aggregate forger sees the public system parameter and honest public key and can request
individual signatures on adaptively chosen messages. Other keys in its output are unrestricted. -/
structure Forger (K M PK S A R : Type) where
  coins : PMF R
  run : K → PK → R → OracleComp M S (Statement PK M × A)

/-- A fresh message occurs under the honest public key somewhere in the aggregate. -/
abbrev Fresh {M PK S : Type} (pk : PK) (x : Statement PK M) (log : List (M × S)) : Prop :=
  ∃ i : Fin x.1, x.2.1 i = pk ∧ x.2.2 i ∉ log.map Prod.fst

/-- Aggregate existential unforgeability with one honest challenge key: accept the output and
require an unqueried message under that key. The adversary chooses all other public keys. -/
noncomputable def forgeryAdvantage {K M PK SK S A R : Type} [DecidableEq M] [DecidableEq PK]
    (params : PMF K) (Sch : K → AggregateScheme M PK SK S A) (Adv : Forger K M PK S A R) : ℝ :=
  winProb (params.bind fun d => (Sch d).signature.gen.bind fun keys => Adv.coins.bind fun r =>
    (OracleComp.evalLog ((Sch d).signature.sign keys.2) (Adv.run d keys.1 r)).map fun out =>
      decide ((Sch d).verify out.1.1 out.1.2 = true ∧ Fresh keys.1 out.1.1 out.2))

/-- Simulate the public hash parameter independently, keep the signing oracle, and strip the
digest from the forged aggregate. The original scheme has the trivial system parameter `Unit`. -/
noncomputable def stripDigest {K M PK S A D R : Type}
    (H : HashFamily K (Statement PK M) D) (Adv : Forger K M PK S (A × D) R) :
    Forger Unit M PK S A (K × R) where
  coins := H.gen.bind fun d => Adv.coins.map fun r => (d, r)
  run _ pk dr := PFunctor.FreeM.bind (Adv.run dr.1 pk dr.2) fun out =>
    .pure (out.1, out.2.1)

/-- The aggregation of `appendHash` maps the underlying aggregation, appending the digest. -/
private theorem appendHash_aggregate {K M PK SK S A D : Type} [DecidableEq D]
    (Sch : AggregateScheme M PK SK S A) (H : HashFamily K (Statement PK M) D) (d : K)
    (x : Statement PK M) (ss : Fin x.1 → S) :
    (appendHash Sch H d).aggregate x ss = (Sch.aggregate x ss).map fun a => (a, H.hash d x) :=
  rfl

/-- The verification of `appendHash` checks the underlying aggregate and the digest. -/
private theorem appendHash_verify {K M PK SK S A D : Type} [DecidableEq D]
    (Sch : AggregateScheme M PK SK S A) (H : HashFamily K (Statement PK M) D) (d : K)
    (x : Statement PK M) (a : A × D) :
    (appendHash Sch H d).verify x a = (Sch.verify x a.1 && decide (H.hash d x = a.2)) :=
  rfl

/-- Appending the digest preserves correctness: honestly aggregated signatures still verify, and
the appended digest matches by definition. -/
private theorem correct_appendHash {K M PK SK S A D : Type} [DecidableEq D]
    (Sch : AggregateScheme M PK SK S A) (H : HashFamily K (Statement PK M) D) (d : K)
    (h : Sch.Correct) : (appendHash Sch H d).Correct := by
  refine ⟨h.1, fun x ss hss a ha => ?_⟩
  rw [appendHash_aggregate, PMF.mem_support_map_iff] at ha
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  rw [appendHash_verify, Bool.and_eq_true]
  exact ⟨h.2 x ss hss a₀ ha₀, decide_eq_true rfl⟩

/-- One aggregate valid for two distinct vector pairs yields a collision: both digests equal the
appended one. -/
private theorem isCollision_of_verifies {K M PK SK S A D : Type} [DecidableEq D]
    (Sch : AggregateScheme M PK SK S A) (H : HashFamily K (Statement PK M) D) (d : K)
    {x₁ x₂ : Statement PK M} {a : A × D}
    (hne : x₁ ≠ x₂) (h₁ : (appendHash Sch H d).verify x₁ a = true)
    (h₂ : (appendHash Sch H d).verify x₂ a = true) :
    IsCollision (H.hash d) (x₁, x₂) := by
  rw [appendHash_verify, Bool.and_eq_true] at h₁ h₂
  obtain ⟨-, e₁⟩ := h₁
  obtain ⟨-, e₂⟩ := h₂
  exact ⟨hne, (of_decide_eq_true e₁).trans (of_decide_eq_true e₂).symm⟩

/-- The binding advantage is at most the collision advantage of the extraction, on the same key
and the same coins. -/
private theorem bindingAdvantage_le_collAdvantage {K M PK SK S A D R : Type}
    [DecidableEq M] [DecidableEq PK] [DecidableEq D]
    (Sch : AggregateScheme M PK SK S A) (H : HashFamily K (Statement PK M) D)
    (Adv : BindingAdversary K PK M (A × D) R) :
    bindingAdvantage H.gen (appendHash Sch H) Adv ≤ collAdvantage H (bindingReduction Adv) := by
  refine winProb_bind_map_mono _ _ fun d _ r hw => ?_
  obtain ⟨hne, h₁, h₂⟩ := of_decide_eq_true hw
  exact decide_eq_true (isCollision_of_verifies Sch H d hne h₁ h₂)

/-- Evaluating a digest-stripping continuation records the same transcript and maps each output. -/
private theorem evalLog_bind_pure {X Y α β : Type} (O : X → PMF Y)
    (c : OracleComp X Y α) (f : α → β) :
    OracleComp.evalLog O (PFunctor.FreeM.bind c fun a => .pure (f a)) =
      (OracleComp.evalLog O c).map fun p => (f p.1, p.2) := by
  induction c with
  | pure a => simp [PFunctor.FreeM.bind, OracleComp.evalLog, PMF.pure_map]
  | liftBind x k ih =>
      simp only [PFunctor.FreeM.bind, OracleComp.evalLog_liftBind, ih, PMF.map_bind, PMF.map_comp,
        Function.comp_def]

/-- Monotonicity of `(· true)` through a bind, in the continuation. -/
private theorem bind_true_mono {α : Type} (μ : PMF α) {F G : α → PMF Bool}
    (h : ∀ a, F a true ≤ G a true) : (μ.bind F) true ≤ (μ.bind G) true := by
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun a => ?_
  exact mul_le_mul_right (h a) _

/-- Monotonicity of `(· true)` through a map, in the outcome function. -/
private theorem map_true_mono {β : Type} (ρ : PMF β) {f g : β → Bool}
    (h : ∀ b, f b = true → g b = true) : (ρ.map f) true ≤ (ρ.map g) true := by
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun b => ?_
  by_cases hf : f b = true
  · simp [hf, h b hf]
  · simp [hf]

/-- The forgery advantage against the transformed scheme is at most the advantage of the
digest-stripping forger against the original scheme: stripping drops the digest check, so a
forgery that verifies with it also verifies without it. -/
private theorem forgeryAdvantage_le_stripDigest {K M PK SK S A D R : Type}
    [DecidableEq M] [DecidableEq PK] [DecidableEq D]
    (Sch : AggregateScheme M PK SK S A) (H : HashFamily K (Statement PK M) D)
    (Adv : Forger K M PK S (A × D) R) :
    forgeryAdvantage H.gen (appendHash Sch H) Adv ≤
      forgeryAdvantage (PMF.pure ()) (fun _ => Sch) (stripDigest H Adv) := by
  simp only [forgeryAdvantage, stripDigest, PMF.pure_bind, PMF.bind_bind, PMF.bind_map,
    evalLog_bind_pure, PMF.map_comp]
  conv_rhs => rw [PMF.bind_comm]
  rw [winProb, winProb]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine bind_true_mono _ fun d => bind_true_mono _ fun keys => bind_true_mono _ fun r => ?_
  refine map_true_mono _ fun p hp => ?_
  obtain ⟨hv, hf⟩ := of_decide_eq_true hp
  rw [appendHash_verify, Bool.and_eq_true] at hv
  exact decide_eq_true ⟨hv.1, hf⟩

/-- **Appending a collision-resistant hash makes aggregate signatures binding and preserves
unforgeability.** If the keyed hash family is collision resistant (against the admissible class
`AdmC`), generate a hash key independently as a public system parameter, append the hash of the
entire aligned public-key/message vector pair, and check it together with the underlying
aggregate signature.
The resulting scheme remains correct, has negligible probability of one aggregate verifying
under two distinct vector pairs, and preserves aggregate existential unforgeability.

Unforgeability uses the single honest challenge-key experiment with a signing oracle and
adversarially chosen remaining keys. Efficiency is represented by explicit admissible families,
as in the framework: `hbind` and `hstrip` require the collision extraction and digest-stripping
reductions to preserve admissibility, including independent hash-key generation. Query bounds
alone do not express polynomial time. The message, public-key, and binding-coin types are
nonempty (the forger coin type may be empty); hash evaluation and the scheme algorithms are
abstract, as in `HashFamily` and `SigScheme`. For the computational interpretation, the classes
are the intended efficient algorithms, and hash evaluation and key generation are efficient.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
version 0.6, 2023, aggregate-signature binding transform. -/
public theorem appendHash_binding_and_unforgeability
    {K M PK SK S A D RB RF : ℕ → Type}
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (PK n)] [∀ n, DecidableEq (D n)]
    [∀ n, Nonempty (M n)] [∀ n, Nonempty (PK n)]
    [∀ n, Nonempty (RB n)]
    (Sch : (n : ℕ) → AggregateScheme (M n) (PK n) (SK n) (S n) (A n))
    (H : (n : ℕ) → HashFamily (K n) (Statement (PK n) (M n)) (D n))
    (AdmB : ((n : ℕ) → BindingAdversary (K n) (PK n) (M n) (A n × D n) (RB n)) → Prop)
    (AdmC : ((n : ℕ) → CollisionFinder (K n) (Statement (PK n) (M n)) (RB n)) → Prop)
    (AdmF : ((n : ℕ) → Forger (K n) (M n) (PK n) (S n) (A n × D n) (RF n)) → Prop)
    (AdmU : ((n : ℕ) → Forger Unit (M n) (PK n) (S n) (A n) (K n × RF n)) → Prop)
    (hcorrect : ∀ n, (Sch n).Correct)
    (hbind : ∀ Adv, AdmB Adv → AdmC (fun n => bindingReduction (Adv n)))
    (hstrip : ∀ Adv, AdmF Adv → AdmU (fun n => stripDigest (H n) (Adv n)))
    (hcollision : CollisionResistant H RB AdmC)
    (hunforgeable : AsymptoticallySecure
      (fun n Adv => forgeryAdvantage (PMF.pure ()) (fun _ => Sch n) Adv) AdmU) :
    (∀ n d, (appendHash (Sch n) (H n) d).Correct) ∧
    AsymptoticallySecure
      (fun n Adv => bindingAdvantage (H n).gen (appendHash (Sch n) (H n)) Adv) AdmB ∧
    AsymptoticallySecure
      (fun n Adv => forgeryAdvantage (H n).gen (appendHash (Sch n) (H n)) Adv) AdmF := by
  refine ⟨fun n d => correct_appendHash (Sch n) (H n) d (hcorrect n), ?_, ?_⟩
  · exact AsymptoticallySecure.of_reduction (fun Adv n => bindingReduction (Adv n)) hbind
      negligibleAdv_zero
      (fun Adv _ n => by
        simpa using bindingAdvantage_le_collAdvantage (Sch n) (H n) (Adv n))
      hcollision
  · exact AsymptoticallySecure.of_reduction (fun Adv n => stripDigest (H n) (Adv n)) hstrip
      negligibleAdv_zero
      (fun Adv _ n => by
        simpa using forgeryAdvantage_le_stripDigest (Sch n) (H n) (Adv n))
      hunforgeable

end Cslib.Crypto.AggregateSignatureBinding

end
