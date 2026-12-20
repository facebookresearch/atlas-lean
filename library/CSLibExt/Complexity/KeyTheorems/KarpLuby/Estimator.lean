/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Karp-Luby estimator on encoded inputs
-/
module

public import CSLibExt.Complexity.KeyTheorems.KarpLuby.Spec
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# The Karp-Luby estimator on encoded inputs

The Karp-Luby estimate (`estimate`) as a function of a bitstring instance, a string of random
bits and a precision given in unary. The instance decodes, under the canonical bitstring
encoding, to a pair of a bitstring $u$, whose length $m$ is the number of variables, and a DNF
formula; instances that do not decode, or whose formula mentions a variable $v \ge m$, get the
estimate $0$.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding

/-- **Karp-Luby estimator on encoded inputs.** For a bitstring instance $x$, random bits $r$
and a precision bitstring $w$ of length $n$: if $x$ decodes, under the canonical bitstring
encoding, to a pair $(u, \varphi)$ of a bitstring $u$ of length $m$ and a DNF formula
$\varphi$ all of whose variables are less than $m$, the value is the Karp-Luby estimate for
$m$ variables, $\varphi$, precision $n$ and random bits $r$; otherwise it is $0$. -/
def estimator (z : List Bool × List Bool × List Bool) : ℕ :=
  match bitDecode (α := List Bool × List (List (ℕ × Bool))) z.1 with
  | some (u, φ) => if varsBelow u.length φ then estimate u.length φ z.2.2.length z.2.1 else 0
  | none => 0

/-- **Decoded DNF instance.** For a bitstring $x$: if $x$ decodes, under the canonical bitstring
encoding, to a pair $(u, \varphi)$ of a bitstring $u$ of length $m$ and a DNF formula $\varphi$,
the value is $(b, (u, \varphi))$, where $b$ records whether every variable of $\varphi$ is less
than $m$; otherwise it is $(\mathrm{false}, (u_0, \varphi_0))$ with $u_0$ and $\varphi_0$ empty. -/
def decodeInstance (x : List Bool) : Bool × (List Bool × List (List (ℕ × Bool))) :=
  match bitDecode (α := List Bool × List (List (ℕ × Bool))) x with
  | some (u, φ) => (varsBelow u.length φ, (u, φ))
  | none => (false, ([], []))

end MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
