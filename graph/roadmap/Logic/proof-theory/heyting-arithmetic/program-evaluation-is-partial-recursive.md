# Program evaluation is partial recursive

For a [program](program-godel-numbers.md) $c \in C$ and $x \in \mathbb{N}$, let $U(c,x)$ be
its possibly undefined output on $x$. With programs encoded by their Gödel numbers,
$U : C \times \mathbb{N} \rightharpoonup \mathbb{N}$ is partial recursive **jointly** in
program and input.

Here evaluation uses the [pairing function](primitive-recursive-pairing.md) $P$ and the following
rules. Write $f$ and $g$ for the partial functions computed by the subprograms. A computation
is undefined if a value it needs is undefined.

- The four basic programs return $0$, $x+1$, and the two coordinates of $x$ under $P$, respectively.
- Pairing returns $P(f(x),g(x))$ and composition returns $f(g(x))$.
- Primitive recursion computes $h$ with $h(P(a,0))=f(a)$ and
  $h(P(a,k+1))=g(P(a,P(k,h(P(a,k)))))$ for $a,k \in \mathbb{N}$.
- Minimization on $P(a,m)$, for $a,m \in \mathbb{N}$, tests $f(P(a,n))$ in order from $n=m$
  upwards. It returns the first $n$ giving zero and is undefined if a test diverges before
  a zero is found or if no zero is found.

## Sources

- Mathlib, [`Nat.Partrec.Code.eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L458-L472 "Nat.Partrec.Code.eval") and
  [`Nat.Partrec.Code.eval_part`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L1011-L1015 "Nat.Partrec.Code.eval_part").
