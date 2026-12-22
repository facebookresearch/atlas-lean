# The natural numbers are first-order definable in a number ring

**Theorem (J. Robinson).** Let $K$ be a number field of degree $d=[K:\mathbb{Q}]$, and let $R=\mathcal{O}_K$ be its ring of integers. The subset $\mathbb{N}=\{0,1,2,\ldots\}$ of $R$ is definable without parameters in the first-order language of rings.

For $a,f,g,h\in R$, let

$$
\rho(a,f,g,h)\;\Longleftrightarrow\; f\ne 0\ \wedge\ \bigwedge_{j=1}^{d}(a+j\mid f)\ \wedge\ (1+ag\mid h).
$$

The conjunction has fixed length for $K$, each $j$ stands for the ring numeral formed from $1$, and $u\mid v$ abbreviates $\exists b\,(v=ub)$. For $x\in R$, the defining formula is

$$
\exists f\,\exists g\,\exists h\,\bigl(\rho(0,f,g,h)\wedge\forall a\,[\rho(a,f,g,h)\Rightarrow (a=x\vee\rho(a+1,f,g,h))]\bigr).
$$

For any witnesses $f,g,h$, the set of $a$ satisfying $\rho$ is finite by the consecutive-divisor lemma. It contains $0$ and contains the successor of each of its elements except possibly $x$. If $x$ were not a natural number, the set would contain every natural number, contradicting finiteness.

Conversely, for $n\in\mathbb{N}$ take $f=(n+d)!$ and let $S$ be the finite set of $a\in R$ for which all $a+1,\ldots,a+d$ divide $f$. In particular, $0,\ldots,n$ belong to $S$. Choose a positive integer $g$ large enough that $a-b\mid g$ for distinct $a,b\in S$ and that $1+ag$ is a nonunit for every nonzero $a\in S$. The elements $1+ag$ for $a\in S$ are pairwise relatively prime: a prime ideal containing $1+ag$ and $1+bg$ would contain $(a-b)g$, hence $g^2$ and $g$, which is incompatible with containing $1+ag$.

Set $h=\prod_{i=1}^{n}(1+ig)$, with empty product $1$. Then $1+ag$ divides $h$ for $a=1,\ldots,n$, and it also divides $h$ for $a=0$, when it equals $1$. For any other $a$ in $S$, the element $1+ag$ is a nonunit relatively prime to $h$ and therefore does not divide it. Thus $\rho$ selects exactly $0,\ldots,n$, giving witnesses for the formula at $x=n$.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../number-fields-embeddings/ring-of-integers.md)

## Proof depends on

- [Finiteness of consecutive divisor blocks in a number ring](finite-consecutive-divisor-blocks.md)

## Sources

- Jochen Koenigsmann, *Undecidability in number theory*, in *Model Theory in Algebra, Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, https://doi.org/10.1007/978-3-642-54936-6_5; [arXiv:1309.0441v1](https://arxiv.org/pdf/1309.0441v1), §2.3, p. 16, proof of Theorem 2.13, the formula for $n\in\mathbb{N}$ and its verification.
