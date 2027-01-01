# Mutual-information lower bound for decoding a uniform message

Let $m\ge 2$ be an integer, let $X$ be uniform on $\{0,1\}^m$, and let $Z$ be a random variable on the same probability space taking values in $\{0,1\}^m$. Suppose $0<\varepsilon<1$ and $\Pr(Z=b\mid X=b)\ge 1-\varepsilon/2$ for every $b\in\{0,1\}^m$. For a finite-valued random variable $W$, let $H(W)=-\sum_w\Pr(W=w)\log_2\Pr(W=w)$, with zero-probability terms set to zero. Define $I(X;Z)=H(X)+H(Z)-H((X,Z))$. Then

$$
I(X;Z)\ge (1-\varepsilon)m-1.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Watrous, The Theory of Quantum Information, Cambridge University Press, 2018 (author pre-publication copy), Section 8.1.2, proof of Theorem 8.27, equations (8.139)–(8.140) and (8.143)–(8.148), pp. 492–493. https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf
