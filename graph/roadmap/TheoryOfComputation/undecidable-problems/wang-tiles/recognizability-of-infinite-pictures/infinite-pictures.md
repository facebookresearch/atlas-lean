# Infinite pictures over a finite alphabet

Let $\Sigma$ be a finite alphabet, let $\#$ be a symbol outside $\Sigma$, and put $\widehat\Sigma=\Sigma\cup\{\#\}$. An **$\omega$-picture** over $\Sigma$ is a function $p:\omega\times\omega\to\widehat\Sigma$ satisfying

$$
p(i,0)=p(0,i)=\#\quad(i\geq 0),\qquad p(i,j)\in\Sigma\quad(i,j>0).
$$

Here $\omega=\{0,1,2,\ldots\}$. Write $\Sigma^{\omega,\omega}$ for the set of these pictures. An $\omega$-picture language is a subset of $\Sigma^{\omega,\omega}$. For $j\geq 1$, row $j$ is the word $p(1,j)p(2,j)p(3,j)\cdots$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). §2, definition of an $\omega$-picture and its rows in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
