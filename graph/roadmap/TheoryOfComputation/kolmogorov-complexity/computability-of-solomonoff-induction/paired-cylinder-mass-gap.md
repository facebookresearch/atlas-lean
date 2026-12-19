# Encoding membership by the masses of two binary cylinders

Fix a universal monotone machine $U$ with binary output. Let
$A\in\Pi^0_2\setminus\Delta^0_2$ be given by
$n\in A\iff\forall k\,\exists i\,S(n,k,i)$ for a computable relation
$S$ on natural numbers. There is a universal monotone machine $U'$ such
that, for every $n\in\mathbb N$, the words $u_n=1^{n+1}0$ and
$v_n=0^{n+1}1$ satisfy

$$
\overline M_{U'}(u_n)=\overline M_{U'}(v_n)+2^{-n-2}\mathbf 1_A(n).
$$

Here $\mathbf 1_A(n)$ is $1$ for $n\in A$ and $0$ otherwise. For a finite
word $w$, $\overline M_{U'}(w)$ is the probability on fair random input bits
that $U'$ writes an infinite output starting with $w$.

## Construction

On input beginning with $1^{n+1}0$, the machine runs the output program
$p_n$: it writes $u_n$ and then one zero for each successive witness search
that succeeds. On $00p$ it runs $U(p)$ unchanged; on $01p$ it runs $U(p)$
with its output bits interchanged. The $00$ branch preserves universality.
The two simulation branches together contribute the same mass to each of the
two cylinders, namely

$$
\tfrac14\bigl(\overline M_U(u_n)+\overline M_U(v_n)\bigr).
$$

No witness program writes a word beginning with $v_n$. Among the witness
programs, only $p_n$ can contribute to the cylinder of $u_n$; its input prefix has probability
$2^{-n-2}$. It contributes this mass exactly when its output is infinite.

## Depends on

- [Solomonoff's prior and the measure mixture](solomonoff-s-prior-and-the-measure-mixture.md)
- [The arithmetical class $\Pi_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [The arithmetical class $\Delta_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-delta.md)

## Proof depends on

- [Testing a universal–existential condition by infinite output](infinite-output-test.md)

## Sources

- J. Leike and M. Hutter, [*On the Computability of Solomonoff Induction and Knowledge-Seeking*](https://doi.org/10.1007/978-3-319-24486-0_24), ALT 2015, pp. 364–378. [arXiv:1507.04124v1](https://arxiv.org/abs/1507.04124v1), proof of Theorem 4: the three branches of $U'$ and the displayed identity following them.
