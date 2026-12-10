# The ring of integers of a quadratic field

Let $K$ be a number field with
$[K : \mathbb{Q}] = 2$ and let $\theta \in K$ satisfy $\theta^2 = m$ for a squarefree integer
$m \ne 1$. Put $\omega = (1 + \theta)/2$ if $m \equiv 1 \pmod 4$ and $\omega = \theta$ otherwise.
Then $x \in K$ lies in $\mathcal{O}_K$ (`integralClosure ℤ K`) if and only if $x = a + b\omega$
for some $a, b \in \mathbb{Z}$.

F. Keune, *Number Fields* (2023), Theorem 1.9 ("Integers of a quadratic number field"), p. 7:
"Let m ∈ Z be squarefree and ≠ 1. The integers in Q(√m) are the numbers a + b√m with a, b ∈ Z
if m ≡ 2, 3 (mod 4) and in case m ≡ 1 (mod 4) the integers are the numbers (a + b√m)/2 with
a, b ∈ Z and a ≡ b (mod 2)", in the form of Corollary 1.11, p. 8: "the integers in Q(√m) form
the subring Z[ωm]".
