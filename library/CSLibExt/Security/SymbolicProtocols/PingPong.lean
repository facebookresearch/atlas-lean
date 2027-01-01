/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Logic.Relation

/-!
# Ping-pong protocols with one message variable

Terms with randomized encryption and signature, processes with replicated input-output rules,
their traces against an active attacker, and the syntactic class of ping-pong protocols, bundled
with the traces in `pingPongProtocols`.

## References

* [R. Chrétien, V. Cortier and S. Delaune, *From security protocols to pushdown automata*
  (Section 2 and Definition 3.1)][chretien2015pushdown] (not read; unverified)
-/

public section

namespace Cslib.Security.SymbolicProtocols.PingPong

/-! ### Terms -/

-- Sorts of the signature: random numbers, symmetric keys, private keys, public keys and messages.
inductive TermSort where
  | rand
  | symKey
  | privKey
  | pubKey
  | msg
  deriving DecidableEq

-- A signature over names `N` and constants `C`: the sort of each constant, the constants the
-- attacker may use, the inverse `k⁻¹` of each key `k`, and the names drawn by the attacker (the
-- other names are drawn by the participants).
structure Signature (N C : Type*) where
  sortOf : C → TermSort
  isPublic : C → Prop
  inv : C → C
  isAttackerName : N → Prop

-- The randomized constructors `senc`, `aenc` and `sign`, each applied to a message, a key and a
-- random number.
inductive Ctor where
  | senc
  | aenc
  | sign
  deriving DecidableEq

-- The destructors `sdec`, `adec` and `check`, each applied to a message and a key.
inductive Dtor where
  | sdec
  | adec
  | check
  deriving DecidableEq

-- Terms over names `N`, constants `C` and variables `X`: a name, a constant, a variable,
-- `f(m, k, r)` for a constructor `f`, or `g(m, k)` for a destructor `g`. There is no pairing and no
-- hash function.
inductive Term (N C X : Type*) where
  | name (n : N)
  | const (c : C)
  | var (x : X)
  | ctor (f : Ctor) (m k r : Term N C X)
  | dtor (g : Dtor) (m k : Term N C X)
  deriving DecidableEq

attribute [nolint docBlame] TermSort Signature Signature.sortOf Signature.isPublic Signature.inv
  Signature.isAttackerName Ctor Dtor Term

namespace Term

variable {N C X Y : Type*}

-- The variables of a term, one entry per occurrence.
def vars : Term N C X → List X
  | name _ => []
  | const _ => []
  | var x => [x]
  | ctor _ m k r => m.vars ++ k.vars ++ r.vars
  | dtor _ m k => m.vars ++ k.vars

-- The names of a term, one entry per occurrence.
def names : Term N C X → List N
  | name n => [n]
  | const _ => []
  | var _ => []
  | ctor _ m k r => m.names ++ k.names ++ r.names
  | dtor _ m k => m.names ++ k.names

-- The constants of a term, one entry per occurrence.
def consts : Term N C X → List C
  | name _ => []
  | const c => [c]
  | var _ => []
  | ctor _ m k r => m.consts ++ k.consts ++ r.consts
  | dtor _ m k => m.consts ++ k.consts

-- A term in which no destructor occurs.
def NoDtor : Term N C X → Prop
  | name _ => True
  | const _ => True
  | var _ => True
  | ctor _ m k r => m.NoDtor ∧ k.NoDtor ∧ r.NoDtor
  | dtor _ _ _ => False

-- Substitution: replace each variable `x` by `θ x`.
def bind (θ : X → Term N C Y) : Term N C X → Term N C Y
  | name n => name n
  | const c => const c
  | var x => θ x
  | ctor f m k r => ctor f (m.bind θ) (k.bind θ) (r.bind θ)
  | dtor g m k => dtor g (m.bind θ) (k.bind θ)

-- Partial substitution: replace each variable `x` by the term `θ x`, or fail if `θ x` is `none`.
def bindOpt (θ : X → Option (Term N C Y)) : Term N C X → Option (Term N C Y)
  | name n => some (name n)
  | const c => some (const c)
  | var x => θ x
  | ctor f m k r => do
      let m' ← m.bindOpt θ
      let k' ← k.bindOpt θ
      let r' ← r.bindOpt θ
      pure (ctor f m' k' r')
  | dtor g m k => do
      let m' ← m.bindOpt θ
      let k' ← k.bindOpt θ
      pure (dtor g m' k')

-- Replace every occurrence of the name `n` by `n'`.
def renameName [DecidableEq N] (n n' : N) : Term N C X → Term N C X
  | name a => name (if a = n then n' else a)
  | const c => const c
  | var x => var x
  | ctor f m k r => ctor f (m.renameName n n') (k.renameName n n') (r.renameName n n')
  | dtor g m k => dtor g (m.renameName n n') (k.renameName n n')

attribute [nolint docBlame] vars names consts NoDtor bind bindOpt renameName

end Term

/-! ### Sorts of terms -/

-- The key sort of a constructor: `senc` takes a symmetric key, `aenc` a public key and `sign` a
-- private key.
def Ctor.keySort : Ctor → TermSort
  | .senc => .symKey
  | .aenc => .pubKey
  | .sign => .privKey

-- The key sort of a destructor: `sdec` takes a symmetric key, `adec` a private key and `check` a
-- public key.
def Dtor.keySort : Dtor → TermSort
  | .sdec => .symKey
  | .adec => .privKey
  | .check => .pubKey

namespace Term

variable {N C X : Type*}

-- The sort of a term, given the sorts `varSort` of the variables: names are random numbers,
-- constants and variables have their given sorts, and applications are messages.
def sort (σ : Signature N C) (varSort : X → TermSort) : Term N C X → TermSort
  | name _ => .rand
  | const c => σ.sortOf c
  | var x => varSort x
  | ctor _ _ _ _ => .msg
  | dtor _ _ _ => .msg

-- Well-sorted terms, given the sorts `varSort` of the variables: in `f(m, k, r)` the key `k` has
-- the key sort of `f` and `r` is a random number, and in `g(m, k)` the key `k` has the key sort of
-- `g`, at every position.
def WellSorted (σ : Signature N C) (varSort : X → TermSort) : Term N C X → Prop
  | name _ => True
  | const _ => True
  | var _ => True
  | ctor f m k r => m.WellSorted σ varSort ∧ k.WellSorted σ varSort ∧ r.WellSorted σ varSort ∧
      k.sort σ varSort = f.keySort ∧ r.sort σ varSort = .rand
  | dtor g m k => m.WellSorted σ varSort ∧ k.WellSorted σ varSort ∧
      k.sort σ varSort = g.keySort

end Term

attribute [nolint docBlame] Ctor.keySort Dtor.keySort Term.sort Term.WellSorted

/-! ### Rewriting -/

variable {N C X : Type*}

-- The rewrite rules `sdec(senc(x, k, z), k) → x`, `adec(aenc(x, k, z), k⁻¹) → x` and
-- `check(sign(x, k, z), k⁻¹) → x`.
inductive RootRule (σ : Signature N C) : Term N C X → Term N C X → Prop
  | sdec (x k z : Term N C X) :
      RootRule σ (.dtor .sdec (.ctor .senc x k z) k) x
  | adec (x z : Term N C X) (k : C) :
      RootRule σ (.dtor .adec (.ctor .aenc x (.const k) z) (.const (σ.inv k))) x
  | check (x z : Term N C X) (k : C) :
      RootRule σ (.dtor .check (.ctor .sign x (.const k) z) (.const (σ.inv k))) x

-- One application of a rewrite rule at any position of a term.
inductive Rewrite (σ : Signature N C) : Term N C X → Term N C X → Prop
  | root {s t : Term N C X} : RootRule σ s t → Rewrite σ s t
  | ctor₁ (f : Ctor) {m m' : Term N C X} (k r : Term N C X) :
      Rewrite σ m m' → Rewrite σ (.ctor f m k r) (.ctor f m' k r)
  | ctor₂ (f : Ctor) (m : Term N C X) {k k' : Term N C X} (r : Term N C X) :
      Rewrite σ k k' → Rewrite σ (.ctor f m k r) (.ctor f m k' r)
  | ctor₃ (f : Ctor) (m k : Term N C X) {r r' : Term N C X} :
      Rewrite σ r r' → Rewrite σ (.ctor f m k r) (.ctor f m k r')
  | dtor₁ (g : Dtor) {m m' : Term N C X} (k : Term N C X) :
      Rewrite σ m m' → Rewrite σ (.dtor g m k) (.dtor g m' k)
  | dtor₂ (g : Dtor) (m : Term N C X) {k k' : Term N C X} :
      Rewrite σ k k' → Rewrite σ (.dtor g m k) (.dtor g m k')

attribute [nolint docBlame] RootRule Rewrite

/-! ### Processes -/

-- Processes over terms `Term N C X` and channels `Ch`: `0`, input `in(c, u).P`, output
-- `out(c, u).P`, parallel composition `P | Q`, replication `!P` and name generation `new n.P`. The
-- input binds the variables of its pattern `u` in `P`.
inductive Proc (N C X Ch : Type*) where
  | nil
  | input (c : Ch) (u : Term N C X) (P : Proc N C X Ch)
  | output (c : Ch) (u : Term N C X) (P : Proc N C X Ch)
  | par (P Q : Proc N C X Ch)
  | repl (P : Proc N C X Ch)
  | new (n : N) (P : Proc N C X Ch)

namespace Proc

variable {Ch : Type*}

-- `P₁ | (P₂ | ⋯ | Pₘ)`; the process `P` for the list `[P]` and `0` for the empty list.
def parList : List (Proc N C X Ch) → Proc N C X Ch
  | [] => nil
  | [P] => P
  | P :: Ps => par P (parList Ps)

-- `new n₁. ⋯ new nₖ. P` for the list `[n₁, …, nₖ]`.
def news (ns : List N) (P : Proc N C X Ch) : Proc N C X Ch :=
  ns.foldr new P

end Proc

attribute [nolint docBlame] Proc Proc.parList Proc.news

/-! ### The class of ping-pong protocols -/

-- For the fixed message variable `x`, the input terms `u ::= x | s | f(u, k, z)` with `s` and `k`
-- constants, `f` a constructor and `z` a variable.
inductive IsInputTerm (x : X) : Term N C X → Prop
  | var : IsInputTerm x (.var x)
  | const (s : C) : IsInputTerm x (.const s)
  | ctor (f : Ctor) {u : Term N C X} (k : C) (z : X) :
      IsInputTerm x u → IsInputTerm x (.ctor f u (.const k) (.var z))

-- For the fixed message variable `x`, the output terms `v ::= x | s | f(v, k, r)` with `s` and `k`
-- constants, `f` a constructor and `r` a name.
inductive IsOutputTerm (x : X) : Term N C X → Prop
  | var : IsOutputTerm x (.var x)
  | const (s : C) : IsOutputTerm x (.const s)
  | ctor (f : Ctor) {v : Term N C X} (k : C) (r : N) :
      IsOutputTerm x v → IsOutputTerm x (.ctor f v (.const k) (.name r))

-- The replicated rule `!in(c, u).new r₁. ⋯ new rₖ. out(c, v)`: its channel, input term, generated
-- names and output term.
structure Branch (N C X Ch : Type*) where
  chan : Ch
  input : Term N C X
  fresh : List N
  output : Term N C X

attribute [nolint docBlame] IsInputTerm IsOutputTerm Branch Branch.chan Branch.input Branch.fresh
  Branch.output

namespace Branch

variable {Ch : Type*}

-- The process `!in(c, u).new r₁. ⋯ new rₖ. out(c, v)` of a rule.
def toProc (b : Branch N C X Ch) : Proc N C X Ch :=
  .repl (.input b.chan b.input (Proc.news b.fresh (.output b.chan b.output .nil)))

-- The sorts of the variables of a rule: the message variable `x` is a message and every other
-- variable a random number.
def varSort [DecidableEq X] (x : X) (y : X) : TermSort :=
  if y = x then .msg else .rand

-- A ping-pong rule for the message variable `x`: an input term in which each variable occurs at
-- most once, an output term in which each name occurs at most once, both well sorted, and the names
-- of the output term among the generated names.
def IsPingPong [DecidableEq X] (σ : Signature N C) (x : X) (b : Branch N C X Ch) : Prop :=
  IsInputTerm x b.input ∧ b.input.vars.Nodup ∧ IsOutputTerm x b.output ∧ b.output.names.Nodup ∧
    b.input.WellSorted σ (varSort x) ∧ b.output.WellSorted σ (varSort x) ∧
    ∀ r ∈ b.output.names, r ∈ b.fresh

end Branch

-- Two terms, their variables renamed apart, have a common instance.
def Unifiable (u u' : Term N C X) : Prop :=
  ∃ θ θ' : X → Term N C X, u.bind θ = u'.bind θ'

-- The rules of groups of rules, each group a channel and its rules, in order.
def rulesOf {Ch : Type*} (groups : List (Ch × List (Term N C X × List N × Term N C X))) :
    List (Branch N C X Ch) :=
  groups.flatMap fun g => g.2.map fun b => ⟨g.1, b.1, b.2.1, b.2.2⟩

-- Groups of ping-pong rules for the message variable `x`, any two distinct rules on the same
-- channel, in the same group or not, having input terms that are not unifiable.
def IsCppGroups {Ch : Type*} [DecidableEq X] (σ : Signature N C) (x : X)
    (groups : List (Ch × List (Term N C X × List N × Term N C X))) : Prop :=
  (∀ b ∈ rulesOf groups, b.IsPingPong σ x) ∧
    ∀ (i j : ℕ) (hi : i < (rulesOf groups).length) (hj : j < (rulesOf groups).length), i ≠ j →
      (rulesOf groups)[i].chan = (rulesOf groups)[j].chan →
      ¬ Unifiable (rulesOf groups)[i].input (rulesOf groups)[j].input

-- The process `|ᵢ |ⱼ !in(cᵢ, uᵢʲ).new rᵢʲ. out(cᵢ, vᵢʲ)` of groups of rules.
def groupsProc {Ch : Type*} (groups : List (Ch × List (Term N C X × List N × Term N C X))) :
    Proc N C X Ch :=
  Proc.parList (groups.map fun g =>
    Proc.parList (g.2.map fun b => (⟨g.1, b.1, b.2.1, b.2.2⟩ : Branch N C X Ch).toProc))

-- The class C_pp: the processes of groups of ping-pong rules for some message variable.
def IsCpp {Ch : Type*} [DecidableEq X] (σ : Signature N C) (P : Proc N C X Ch) : Prop :=
  ∃ (x : X) (groups : List (Ch × List (Term N C X × List N × Term N C X))),
    IsCppGroups σ x groups ∧ P = groupsProc groups

attribute [nolint docBlame] Branch.toProc Branch.varSort Branch.IsPingPong Unifiable rulesOf
  IsCppGroups groupsProc IsCpp

/-! ### Configurations and traces -/

namespace Proc

variable {Ch : Type*}

-- Replace the free occurrences of the name `n` by `n'`; `new n` binds `n` in its continuation.
def renameName [DecidableEq N] (n n' : N) : Proc N C X Ch → Proc N C X Ch
  | nil => nil
  | input c u P => input c (u.renameName n n') (P.renameName n n')
  | output c u P => output c (u.renameName n n') (P.renameName n n')
  | par P Q => par (P.renameName n n') (Q.renameName n n')
  | repl P => repl (P.renameName n n')
  | new a P => if a = n then new a P else new a (P.renameName n n')

-- Replace each free variable `y` by `θ y`; an input `in(c, u)` binds the variables of `u` in its
-- continuation.
def subst [DecidableEq X] (θ : X → Term N C X) : Proc N C X Ch → Proc N C X Ch
  | nil => nil
  | input c u P => input c u (P.subst fun y => if y ∈ u.vars then .var y else θ y)
  | output c u P => output c (u.bind θ) (P.subst θ)
  | par P Q => par (P.subst θ) (Q.subst θ)
  | repl P => repl (P.subst θ)
  | new a P => new a (P.subst θ)

-- The names occurring in a process, free or generated, one entry per occurrence.
def names : Proc N C X Ch → List N
  | nil => []
  | input _ u P => u.names ++ P.names
  | output _ u P => u.names ++ P.names
  | par P Q => P.names ++ Q.names
  | repl P => P.names
  | new a P => a :: P.names

end Proc

-- Messages: terms without variables and without destructors.
def IsMessage (m : Term N C X) : Prop :=
  m.vars = [] ∧ m.NoDtor

-- A recipe for the frame `φ`: its variables are frame variables `wᵢ` with `i` below the length of
-- `φ`, its names are drawn by the attacker and its constants are public.
def IsRecipe (σ : Signature N C) (φ : List (Term N C X)) (R : Term N C ℕ) : Prop :=
  (∀ i ∈ R.vars, i < φ.length) ∧ (∀ n ∈ R.names, σ.isAttackerName n) ∧
    ∀ c ∈ R.consts, σ.isPublic c

-- The recipe `R` applied to the frame `φ` (each `wᵢ` replaced by the `i`-th message, counted from
-- `0`) is a well-sorted term that rewrites to the message `m`.
def RecipeMessage (σ : Signature N C) (φ : List (Term N C X)) (R : Term N C ℕ)
    (m : Term N C X) : Prop :=
  ∃ t, R.bindOpt (fun i => φ[i]?) = some t ∧ t.WellSorted σ (fun _ => .msg) ∧
    Relation.ReflTransGen (Rewrite σ) t m ∧ IsMessage m

-- Configurations: a multiset of processes and a frame, the list of the messages output so far.
abbrev Config (N C X Ch : Type*) := Multiset (Proc N C X Ch) × List (Term N C X)

-- Visible actions: an input `in(c, R)` of the message of the recipe `R` on channel `c`, or an
-- output `out(c, wᵢ)` on channel `c` of the message recorded as the frame variable `wᵢ`.
inductive Action (N C Ch : Type*) where
  | input (c : Ch) (R : Term N C ℕ)
  | output (c : Ch) (w : ℕ)

-- Steps of a configuration. A silent step removes `0`, splits `P | Q`, unfolds `!P` to `P` and
-- `!P`, or replaces `new n.P` by `P` with `n` renamed to a participant name occurring nowhere in
-- the configuration. An input `in(c, u).P` takes the message of a recipe `R` for the frame when it
-- is an instance `uθ` of the pattern, with the visible action `in(c, R)`, and continues as `P` with
-- only the variables of `u` replaced by their values. An output `out(c, u).P` of a message `u`
-- appends `u` to the frame, with the visible action `out(c, wᵢ)` for the new frame variable `wᵢ`,
-- and continues as `P`.
inductive Step {Ch : Type*} [DecidableEq N] [DecidableEq X] (σ : Signature N C) :
    Config N C X Ch → Option (Action N C Ch) → Config N C X Ch → Prop
  | nil (Ps : Multiset (Proc N C X Ch)) (φ : List (Term N C X)) :
      Step σ (Proc.nil ::ₘ Ps, φ) none (Ps, φ)
  | par (P Q : Proc N C X Ch) (Ps : Multiset (Proc N C X Ch)) (φ : List (Term N C X)) :
      Step σ (Proc.par P Q ::ₘ Ps, φ) none (P ::ₘ Q ::ₘ Ps, φ)
  | repl (P : Proc N C X Ch) (Ps : Multiset (Proc N C X Ch)) (φ : List (Term N C X)) :
      Step σ (Proc.repl P ::ₘ Ps, φ) none (P ::ₘ Proc.repl P ::ₘ Ps, φ)
  | new (n n' : N) (P : Proc N C X Ch) (Ps : Multiset (Proc N C X Ch)) (φ : List (Term N C X)) :
      ¬ σ.isAttackerName n' → (∀ Q ∈ Proc.new n P ::ₘ Ps, n' ∉ Q.names) →
      (∀ m ∈ φ, n' ∉ m.names) →
      Step σ (Proc.new n P ::ₘ Ps, φ) none (P.renameName n n' ::ₘ Ps, φ)
  | input (c : Ch) (u : Term N C X) (P : Proc N C X Ch) (Ps : Multiset (Proc N C X Ch))
      (φ : List (Term N C X)) (R : Term N C ℕ) (θ : X → Term N C X) :
      IsRecipe σ φ R → RecipeMessage σ φ R (u.bind θ) →
      Step σ (Proc.input c u P ::ₘ Ps, φ) (some (.input c R))
        (P.subst (fun y => if y ∈ u.vars then θ y else .var y) ::ₘ Ps, φ)
  | output (c : Ch) (u : Term N C X) (P : Proc N C X Ch) (Ps : Multiset (Proc N C X Ch))
      (φ : List (Term N C X)) :
      IsMessage u →
      Step σ (Proc.output c u P ::ₘ Ps, φ) (some (.output c φ.length)) (P ::ₘ Ps, φ ++ [u])

-- Runs: sequences of steps, recording their visible actions in order.
inductive Run {Ch : Type*} [DecidableEq N] [DecidableEq X] (σ : Signature N C) :
    Config N C X Ch → List (Action N C Ch) → Config N C X Ch → Prop
  | refl (K : Config N C X Ch) : Run σ K [] K
  | silent {K K' K'' : Config N C X Ch} {tr : List (Action N C Ch)} :
      Step σ K none K' → Run σ K' tr K'' → Run σ K tr K''
  | visible {K K' K'' : Config N C X Ch} {a : Action N C Ch} {tr : List (Action N C Ch)} :
      Step σ K (some a) K' → Run σ K' tr K'' → Run σ K (a :: tr) K''

-- The traces of a process `P`: the lists `tr` of visible actions and frames `φ` such that `P`
-- alone with the empty frame runs, with the visible actions `tr`, to a configuration with the frame
-- `φ`.
def IsTrace {Ch : Type*} [DecidableEq N] [DecidableEq X] (σ : Signature N C)
    (P : Proc N C X Ch) (tr : List (Action N C Ch)) (φ : List (Term N C X)) : Prop :=
  ∃ Ps : Multiset (Proc N C X Ch), Run σ ({P}, []) tr (Ps, φ)

attribute [nolint docBlame] Proc.renameName Proc.subst Proc.names IsMessage IsRecipe RecipeMessage
  Config Action Step Run IsTrace

/-! ### The page's notion -/

/-- **Ping-pong protocols with one message variable per rule.** Terms are built from names (random
numbers), constants of the sorts random number, symmetric key, private key, public key and
message, and variables by the randomized constructors $\mathrm{senc}(m, k, r)$,
$\mathrm{aenc}(m, k, r)$ and $\mathrm{sign}(m, k, r)$ and the destructors $\mathrm{sdec}(m, k)$,
$\mathrm{adec}(m, k)$ and $\mathrm{check}(m, k)$, with the rewrite rules
$\mathrm{sdec}(\mathrm{senc}(x, k, z), k) \to x$,
$\mathrm{adec}(\mathrm{aenc}(x, k, z), k^{-1}) \to x$ and
$\mathrm{check}(\mathrm{sign}(x, k, z), k^{-1}) \to x$; there is no pairing and no hash function.
For a message variable $x$, the input terms are $u ::= x \mid s \mid f(u, k, z)$ and the output
terms $v ::= x \mid s \mid f(v, k, r)$, with $s$ and $k$ constants, $f$ a constructor, $z$ a
variable and $r$ a name, each variable or name occurring at most once.

The first component is the class $C_{pp}$: the parallel compositions
$\big|_i \big|_j\ !\,\mathrm{in}(c_i, u_i^j).\mathrm{new}\ r_1 \dots \mathrm{new}\ r_{k_i^j}.
\mathrm{out}(c_i, v_i^j)$ of groups of rules, each group on one channel $c_i$, where the names of
each output term are among the names its rule generates, and any two distinct rules on the same
channel have input terms with no common instance after renaming their variables apart. The second
component holds of a process $P$, a list $tr$ of visible actions and a frame $\varphi$ when
$(tr, \varphi)$ is a trace of $P$: starting from $P$ and the empty frame, the attacker feeds each
input the message of a recipe built from the frame, its own names and public constants, each output
extends the frame, and $tr$ lists the inputs $\mathrm{in}(c, R)$ and outputs
$\mathrm{out}(c, w_i)$ in order.

The sort profiles of the constructors and destructors are introduced here: $\mathrm{senc}$ and
$\mathrm{sdec}$ take a symmetric key, $\mathrm{aenc}$ a public key and $\mathrm{adec}$ a private
key, $\mathrm{sign}$ a private key and $\mathrm{check}$ a public key, and the third argument of a
constructor is a random number. Keys as constants, with $k^{-1}$ given by the signature's inverse,
are introduced here. The public constants, a parameter of the signature, are introduced here.
Reading the start constant as one of the constants is introduced here. Determinism between any two
distinct rules on the same channel, also in different groups, is introduced here. Matching an
input syntactically, as an instance of its pattern, against the rewritten message of a recipe is
introduced here; only the variables of the pattern are then replaced in the continuation.
Renaming a generated name to a participant name that occurs nowhere in the configuration is
introduced here. Outputs of messages only, terms with no variable and no destructor, are
introduced here.

Source: as defined on the repository page [Ping-pong protocols with one message variable per
rule](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/computer-security/symbolic-protocol-analysis-and-intruder-models/symbolic-protocol-analysis/ping-pong-protocols-with-one-variable.md),
which credits [R. Chrétien, V. Cortier and S. Delaune, *From security protocols to pushdown
automata* (Section 2 and Definition 3.1)][chretien2015pushdown] (not read; unverified). -/
def pingPongProtocols {Ch : Type*} [DecidableEq N] [DecidableEq X] (σ : Signature N C) :
    Set (Proc N C X Ch) × (Proc N C X Ch → List (Action N C Ch) → List (Term N C X) → Prop) :=
  ({P | IsCpp σ P}, IsTrace σ)

/-! ### Characterisation lemmas -/

section Lemmas

variable {Ch : Type*}

/-- **Membership in the class.** A process is in the first component of `pingPongProtocols σ`
exactly when it is in the class `IsCpp σ`.

Source: derived here. -/
theorem mem_pingPongProtocols_fst_iff [DecidableEq N] [DecidableEq X] {σ : Signature N C}
    {P : Proc N C X Ch} : P ∈ (pingPongProtocols σ).1 ↔ IsCpp σ P := by
  unfold pingPongProtocols; exact Iff.rfl

/-- **Traces in the bundle.** The second component of `pingPongProtocols σ` holds of a process, a
list of visible actions and a frame exactly when they form a trace.

Source: derived here. -/
theorem pingPongProtocols_snd_iff [DecidableEq N] [DecidableEq X] {σ : Signature N C}
    {P : Proc N C X Ch} {tr : List (Action N C Ch)} {φ : List (Term N C X)} :
    (pingPongProtocols σ).2 P tr φ ↔ IsTrace σ P tr φ := by
  unfold pingPongProtocols; exact Iff.rfl

/-- **The class by groups.** A process is in the class exactly when, for some message variable, it
is the process of groups of ping-pong rules satisfying the determinism condition.

Source: derived here. -/
theorem isCpp_iff [DecidableEq X] {σ : Signature N C} {P : Proc N C X Ch} :
    IsCpp σ P ↔ ∃ (x : X) (groups : List (Ch × List (Term N C X × List N × Term N C X))),
      IsCppGroups σ x groups ∧ P = groupsProc groups := by
  unfold IsCpp; exact Iff.rfl

/-- **Groups of ping-pong rules.** Groups of rules satisfy the condition of the class exactly when
every rule is a ping-pong rule and any two distinct rules on the same channel have input terms that
are not unifiable.

Source: derived here. -/
theorem isCppGroups_iff [DecidableEq X] {σ : Signature N C} {x : X}
    {groups : List (Ch × List (Term N C X × List N × Term N C X))} :
    IsCppGroups σ x groups ↔ (∀ b ∈ rulesOf groups, b.IsPingPong σ x) ∧
      ∀ (i j : ℕ) (hi : i < (rulesOf groups).length) (hj : j < (rulesOf groups).length), i ≠ j →
        (rulesOf groups)[i].chan = (rulesOf groups)[j].chan →
        ¬ Unifiable (rulesOf groups)[i].input (rulesOf groups)[j].input := by
  unfold IsCppGroups; exact Iff.rfl

/-- **Rules of groups.** The rules of groups of rules are the rules of each group, in order, each on
its group's channel.

Source: derived here. -/
theorem rulesOf_eq (groups : List (Ch × List (Term N C X × List N × Term N C X))) :
    rulesOf groups = groups.flatMap fun g => g.2.map fun b => ⟨g.1, b.1, b.2.1, b.2.2⟩ := by
  unfold rulesOf; rfl

/-- **Process of groups.** The process of groups of rules is the parallel composition of the
parallel compositions of the processes of the rules of each group.

Source: derived here. -/
theorem groupsProc_eq (groups : List (Ch × List (Term N C X × List N × Term N C X))) :
    groupsProc groups = Proc.parList (groups.map fun g =>
      Proc.parList (g.2.map fun b => (⟨g.1, b.1, b.2.1, b.2.2⟩ : Branch N C X Ch).toProc)) := by
  unfold groupsProc; rfl

/-- **Process of a rule.** The process of a rule is the replicated input, name generations and
output.

Source: derived here. -/
theorem Branch.toProc_eq (b : Branch N C X Ch) :
    b.toProc =
      .repl (.input b.chan b.input (Proc.news b.fresh (.output b.chan b.output .nil))) := by
  unfold Branch.toProc; rfl

/-- **Sorts of the variables of a rule.** The message variable is a message and every other variable
a random number.

Source: derived here. -/
theorem Branch.varSort_eq [DecidableEq X] (x y : X) :
    Branch.varSort x y = if y = x then .msg else .rand := by
  unfold Branch.varSort; rfl

/-- **Ping-pong rules.** A rule is a ping-pong rule for the message variable `x` exactly when its
input term is an input term with distinct variables, its output term an output term with distinct
names, both are well sorted, and the names of the output term are among the generated names.

Source: derived here. -/
theorem Branch.isPingPong_iff [DecidableEq X] {σ : Signature N C} {x : X} {b : Branch N C X Ch} :
    b.IsPingPong σ x ↔ IsInputTerm x b.input ∧ b.input.vars.Nodup ∧ IsOutputTerm x b.output ∧
      b.output.names.Nodup ∧ b.input.WellSorted σ (Branch.varSort x) ∧
      b.output.WellSorted σ (Branch.varSort x) ∧ ∀ r ∈ b.output.names, r ∈ b.fresh := by
  unfold Branch.IsPingPong; exact Iff.rfl

/-- **Unifiable terms.** Two terms are unifiable exactly when substitutions make them equal.

Source: derived here. -/
theorem unifiable_iff (u u' : Term N C X) :
    Unifiable u u' ↔ ∃ θ θ' : X → Term N C X, u.bind θ = u'.bind θ' := by
  unfold Unifiable; exact Iff.rfl

/-- **Messages.** A term is a message exactly when it has no variable and no destructor.

Source: derived here. -/
theorem isMessage_iff (m : Term N C X) : IsMessage m ↔ m.vars = [] ∧ m.NoDtor := by
  unfold IsMessage; exact Iff.rfl

/-- **Recipes.** A term is a recipe for a frame exactly when its variables index the frame, its
names are drawn by the attacker and its constants are public.

Source: derived here. -/
theorem isRecipe_iff (σ : Signature N C) (φ : List (Term N C X)) (R : Term N C ℕ) :
    IsRecipe σ φ R ↔ (∀ i ∈ R.vars, i < φ.length) ∧ (∀ n ∈ R.names, σ.isAttackerName n) ∧
      ∀ c ∈ R.consts, σ.isPublic c := by
  unfold IsRecipe; exact Iff.rfl

/-- **Messages of recipes.** A recipe gives a message from a frame exactly when, with the frame's
messages for its variables, it is a well-sorted term that rewrites to that message.

Source: derived here. -/
theorem recipeMessage_iff (σ : Signature N C) (φ : List (Term N C X)) (R : Term N C ℕ)
    (m : Term N C X) : RecipeMessage σ φ R m ↔ ∃ t, R.bindOpt (fun i => φ[i]?) = some t ∧
      t.WellSorted σ (fun _ => .msg) ∧ Relation.ReflTransGen (Rewrite σ) t m ∧ IsMessage m := by
  unfold RecipeMessage; exact Iff.rfl

/-- **Traces.** A list of visible actions and a frame form a trace of a process exactly when the
process alone with the empty frame runs, with those actions, to a configuration with that frame.

Source: derived here. -/
theorem isTrace_iff [DecidableEq N] [DecidableEq X] (σ : Signature N C) (P : Proc N C X Ch)
    (tr : List (Action N C Ch)) (φ : List (Term N C X)) :
    IsTrace σ P tr φ ↔ ∃ Ps : Multiset (Proc N C X Ch), Run σ ({P}, []) tr (Ps, φ) := by
  unfold IsTrace; exact Iff.rfl

namespace Term

variable {Y : Type*}

/-- **Variables by cases.** A name or a constant has no variable, a variable is its only variable,
and an application has the variables of its arguments in order.

Source: derived here. -/
@[simp] theorem vars_eqns :
    (∀ n : N, (name n : Term N C X).vars = []) ∧ (∀ c : C, (const c : Term N C X).vars = []) ∧
      (∀ x : X, (var x : Term N C X).vars = [x]) ∧
      (∀ (f : Ctor) (m k r : Term N C X), (ctor f m k r).vars = m.vars ++ k.vars ++ r.vars) ∧
      ∀ (g : Dtor) (m k : Term N C X), (dtor g m k).vars = m.vars ++ k.vars := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [vars]

/-- **Names by cases.** A name is its only name, a constant or a variable has no name, and an
application has the names of its arguments in order.

Source: derived here. -/
@[simp] theorem names_eqns :
    (∀ n : N, (name n : Term N C X).names = [n]) ∧ (∀ c : C, (const c : Term N C X).names = []) ∧
      (∀ x : X, (var x : Term N C X).names = []) ∧
      (∀ (f : Ctor) (m k r : Term N C X), (ctor f m k r).names = m.names ++ k.names ++ r.names) ∧
      ∀ (g : Dtor) (m k : Term N C X), (dtor g m k).names = m.names ++ k.names := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [names]

/-- **Constants by cases.** A constant is its only constant, a name or a variable has none, and an
application has the constants of its arguments in order.

Source: derived here. -/
@[simp] theorem consts_eqns :
    (∀ n : N, (name n : Term N C X).consts = []) ∧ (∀ c : C, (const c : Term N C X).consts = [c]) ∧
      (∀ x : X, (var x : Term N C X).consts = []) ∧
      (∀ (f : Ctor) (m k r : Term N C X),
        (ctor f m k r).consts = m.consts ++ k.consts ++ r.consts) ∧
      ∀ (g : Dtor) (m k : Term N C X), (dtor g m k).consts = m.consts ++ k.consts := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [consts]

/-- **Destructor-free terms by cases.** Names, constants and variables have no destructor, an
application of a constructor has none when its arguments have none, and an application of a
destructor has one.

Source: derived here. -/
@[simp] theorem noDtor_eqns :
    (∀ n : N, (name n : Term N C X).NoDtor) ∧ (∀ c : C, (const c : Term N C X).NoDtor) ∧
      (∀ x : X, (var x : Term N C X).NoDtor) ∧
      (∀ (f : Ctor) (m k r : Term N C X), (ctor f m k r).NoDtor ↔ m.NoDtor ∧ k.NoDtor ∧ r.NoDtor) ∧
      ∀ (g : Dtor) (m k : Term N C X), ¬ (dtor g m k).NoDtor := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [NoDtor, not_false_eq_true]

/-- **Substitution by cases.** Substitution keeps names and constants, replaces a variable by its
value, and applies to the arguments of an application.

Source: derived here. -/
@[simp] theorem bind_eqns (θ : X → Term N C Y) :
    (∀ n : N, (name n : Term N C X).bind θ = name n) ∧
      (∀ c : C, (const c : Term N C X).bind θ = const c) ∧ (∀ x : X, (var x).bind θ = θ x) ∧
      (∀ (f : Ctor) (m k r : Term N C X),
        (ctor f m k r).bind θ = ctor f (m.bind θ) (k.bind θ) (r.bind θ)) ∧
      ∀ (g : Dtor) (m k : Term N C X), (dtor g m k).bind θ = dtor g (m.bind θ) (k.bind θ) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [bind]

/-- **Partial substitution by cases.** Partial substitution keeps names and constants, replaces a
variable by its value if it has one, and applies to the arguments of an application, failing when
one of them fails.

Source: derived here. -/
@[simp] theorem bindOpt_eqns (θ : X → Option (Term N C Y)) :
    (∀ n : N, (name n : Term N C X).bindOpt θ = some (name n)) ∧
      (∀ c : C, (const c : Term N C X).bindOpt θ = some (const c)) ∧
      (∀ x : X, (var x).bindOpt θ = θ x) ∧
      (∀ (f : Ctor) (m k r : Term N C X), (ctor f m k r).bindOpt θ = (do
        let m' ← m.bindOpt θ
        let k' ← k.bindOpt θ
        let r' ← r.bindOpt θ
        pure (ctor f m' k' r'))) ∧
      ∀ (g : Dtor) (m k : Term N C X), (dtor g m k).bindOpt θ = (do
        let m' ← m.bindOpt θ
        let k' ← k.bindOpt θ
        pure (dtor g m' k')) := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [bindOpt]

/-- **Renaming a name by cases.** Renaming `n` to `n'` changes the name `n` to `n'`, keeps every
other name, constant and variable, and applies to the arguments of an application.

Source: derived here. -/
@[simp] theorem renameName_eqns [DecidableEq N] (n n' : N) :
    (∀ a : N, (name a : Term N C X).renameName n n' = name (if a = n then n' else a)) ∧
      (∀ c : C, (const c : Term N C X).renameName n n' = const c) ∧
      (∀ x : X, (var x : Term N C X).renameName n n' = var x) ∧
      (∀ (f : Ctor) (m k r : Term N C X), (ctor f m k r).renameName n n' =
        ctor f (m.renameName n n') (k.renameName n n') (r.renameName n n')) ∧
      ∀ (g : Dtor) (m k : Term N C X),
        (dtor g m k).renameName n n' = dtor g (m.renameName n n') (k.renameName n n') := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [renameName]

/-- **Sorts by cases.** A name is a random number, a constant and a variable have their given sorts,
and an application is a message.

Source: derived here. -/
@[simp] theorem sort_eqns (σ : Signature N C) (varSort : X → TermSort) :
    (∀ n : N, (name n : Term N C X).sort σ varSort = .rand) ∧
      (∀ c : C, (const c : Term N C X).sort σ varSort = σ.sortOf c) ∧
      (∀ x : X, (var x : Term N C X).sort σ varSort = varSort x) ∧
      (∀ (f : Ctor) (m k r : Term N C X), (ctor f m k r).sort σ varSort = .msg) ∧
      ∀ (g : Dtor) (m k : Term N C X), (dtor g m k).sort σ varSort = .msg := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [sort]

/-- **Well-sortedness by cases.** Names, constants and variables are well sorted, and an application
is well sorted when its arguments are, its key has the key sort of its function and, for a
constructor, its third argument is a random number.

Source: derived here. -/
@[simp] theorem wellSorted_eqns (σ : Signature N C) (varSort : X → TermSort) :
    (∀ n : N, (name n : Term N C X).WellSorted σ varSort) ∧
      (∀ c : C, (const c : Term N C X).WellSorted σ varSort) ∧
      (∀ x : X, (var x : Term N C X).WellSorted σ varSort) ∧
      (∀ (f : Ctor) (m k r : Term N C X), (ctor f m k r).WellSorted σ varSort ↔
        m.WellSorted σ varSort ∧ k.WellSorted σ varSort ∧ r.WellSorted σ varSort ∧
          k.sort σ varSort = f.keySort ∧ r.sort σ varSort = .rand) ∧
      ∀ (g : Dtor) (m k : Term N C X), (dtor g m k).WellSorted σ varSort ↔
        m.WellSorted σ varSort ∧ k.WellSorted σ varSort ∧ k.sort σ varSort = g.keySort := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
    simp only [WellSorted]

end Term

/-- **Key sorts of constructors.** `senc` takes a symmetric key, `aenc` a public key and `sign` a
private key.

Source: derived here. -/
@[simp] theorem Ctor.keySort_eqns :
    Ctor.senc.keySort = .symKey ∧ Ctor.aenc.keySort = .pubKey ∧ Ctor.sign.keySort = .privKey := by
  simp only [Ctor.keySort, and_self]

/-- **Key sorts of destructors.** `sdec` takes a symmetric key, `adec` a private key and `check` a
public key.

Source: derived here. -/
@[simp] theorem Dtor.keySort_eqns :
    Dtor.sdec.keySort = .symKey ∧ Dtor.adec.keySort = .privKey ∧ Dtor.check.keySort = .pubKey := by
  simp only [Dtor.keySort, and_self]

namespace Proc

/-- **Parallel composition of lists by cases.** The empty list gives `0`, a singleton its process,
and a longer list the parallel composition of its head with the rest.

Source: derived here. -/
@[simp] theorem parList_eqns :
    parList ([] : List (Proc N C X Ch)) = nil ∧ (∀ P : Proc N C X Ch, parList [P] = P) ∧
      ∀ (P Q : Proc N C X Ch) (Ps : List (Proc N C X Ch)),
        parList (P :: Q :: Ps) = par P (parList (Q :: Ps)) := by
  refine ⟨?_, fun _ => ?_, fun _ _ _ => ?_⟩ <;> simp only [parList]

/-- **Iterated name generation by cases.** No name leaves the process unchanged, and a list of names
generates its head first.

Source: derived here. -/
@[simp] theorem news_eqns :
    (∀ P : Proc N C X Ch, news [] P = P) ∧
      ∀ (n : N) (ns : List N) (P : Proc N C X Ch), news (n :: ns) P = new n (news ns P) := by
  refine ⟨fun _ => ?_, fun _ _ _ => ?_⟩ <;> simp only [news, List.foldr_nil, List.foldr_cons]

/-- **Renaming a free name by cases.** Renaming applies to the terms and continuations of a process
and stops at a generation of the renamed name.

Source: derived here. -/
@[simp] theorem renameName_eqns [DecidableEq N] (n n' : N) :
    (nil : Proc N C X Ch).renameName n n' = nil ∧
      (∀ (c : Ch) (u : Term N C X) (P : Proc N C X Ch),
        (input c u P).renameName n n' = input c (u.renameName n n') (P.renameName n n')) ∧
      (∀ (c : Ch) (u : Term N C X) (P : Proc N C X Ch),
        (output c u P).renameName n n' = output c (u.renameName n n') (P.renameName n n')) ∧
      (∀ P Q : Proc N C X Ch, (par P Q).renameName n n' = par (P.renameName n n')
        (Q.renameName n n')) ∧
      (∀ P : Proc N C X Ch, (repl P).renameName n n' = repl (P.renameName n n')) ∧
      ∀ (a : N) (P : Proc N C X Ch),
        (new a P).renameName n n' = if a = n then new a P else new a (P.renameName n n') := by
  refine ⟨?_, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ _ => ?_⟩ <;>
    simp only [renameName]

/-- **Substitution of free variables by cases.** Substitution applies to the terms and continuations
of a process, and an input protects the variables of its pattern in its continuation.

Source: derived here. -/
@[simp] theorem subst_eqns [DecidableEq X] (θ : X → Term N C X) :
    (nil : Proc N C X Ch).subst θ = nil ∧
      (∀ (c : Ch) (u : Term N C X) (P : Proc N C X Ch),
        (input c u P).subst θ = input c u (P.subst fun y => if y ∈ u.vars then .var y else θ y)) ∧
      (∀ (c : Ch) (u : Term N C X) (P : Proc N C X Ch),
        (output c u P).subst θ = output c (u.bind θ) (P.subst θ)) ∧
      (∀ P Q : Proc N C X Ch, (par P Q).subst θ = par (P.subst θ) (Q.subst θ)) ∧
      (∀ P : Proc N C X Ch, (repl P).subst θ = repl (P.subst θ)) ∧
      ∀ (a : N) (P : Proc N C X Ch), (new a P).subst θ = new a (P.subst θ) := by
  refine ⟨?_, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ _ => ?_⟩ <;>
    simp only [subst]

/-- **Names of a process by cases.** A process has the names of its terms and continuations and the
names it generates.

Source: derived here. -/
@[simp] theorem names_eqns :
    (nil : Proc N C X Ch).names = [] ∧
      (∀ (c : Ch) (u : Term N C X) (P : Proc N C X Ch), (input c u P).names = u.names ++ P.names) ∧
      (∀ (c : Ch) (u : Term N C X) (P : Proc N C X Ch), (output c u P).names = u.names ++ P.names) ∧
      (∀ P Q : Proc N C X Ch, (par P Q).names = P.names ++ Q.names) ∧
      (∀ P : Proc N C X Ch, (repl P).names = P.names) ∧
      ∀ (a : N) (P : Proc N C X Ch), (new a P).names = a :: P.names := by
  refine ⟨?_, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ _ => ?_⟩ <;>
    simp only [names]

end Proc

end Lemmas

end Cslib.Security.SymbolicProtocols.PingPong
