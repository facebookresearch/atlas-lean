# The first-row simulation accepting all other pictures

Fix $\Sigma=\{a,b\}$. For an infinite word $w$ let $w^a$ have first row $w$ and all higher rows filled with $a$; put $W^a=\{w^a:w\in W\}$. Write $U=\Sigma^{\omega,\omega}\setminus(\Sigma^\omega)^a$.

If a Turing machine with Büchi acceptance accepts $W\subseteq\Sigma^\omega$, a finite Büchi tiling system recognizes $W^a\cup U$. For the nondeterministic $1'$-accepting machines $\mathcal M_z$ and Büchi tiling systems $T_z$ over $\Sigma$, there is an injective computable $H:\mathbb N\to\mathbb N$ with

$$
L^B(T_{H(z)})=L(\mathcal M_z)^a\cup U\qquad(z\in\mathbb N).
$$

## Depends on

- [One-prime acceptance of infinite words by Turing machines](one-prime-acceptance.md)
- [Büchi acceptance of infinite pictures](buchi-recognition.md)
- [Infinite pictures over a finite alphabet](infinite-pictures.md)

## Proof depends on

- [Simulating infinite words in the first row](first-row-simulation.md)

## Expansion

Separate Büchi recognition of the pictures in $U$, closure under finite union, and the injective index construction for the enlarged language.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Lemmas 5.7–5.8 and the preceding construction in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
