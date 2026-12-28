# Local divisors of a monoid

Let $M$ be a monoid and $c\in M$. Put $M_c=cM\cap Mc$. For $u,v\in M_c$ write $u=xc$ and $v=cy$ with $x,y\in M$ and set

$$
u\circ v=xcy .
$$

Then $\circ$ is well defined and makes $M_c$ a monoid with identity $c$, the **local divisor** of $M$ at $c$. The set $\{x\in M:cx\in Mc\}$ is a submonoid of $M$, and $x\mapsto cx$ is a surjective monoid homomorphism from it onto $(M_c,\circ)$. If $M$ is finite and $c$ is not invertible, then $|M_c|<|M|$.

The same formula $w\circ v=xcy$ for $w=xc\in Mc$ and $v=cy\in M_c$ defines a right action of the monoid $(M_c,\circ)$ on the set $Mc$.

## Depends on

None.

## Expansion

Find the locator in the paper of Diekert, Kufleitner and Steinberg and compare the statement with it. The proof is a direct verification.

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77 (not read; unverified), for the notion of a local divisor.
- The assertions are derived here.
