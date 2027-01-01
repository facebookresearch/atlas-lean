# Sums and prefix sum words of words over a numeric alphabet

Let $\Gamma$ be an alphabet whose letters are real numbers, distinct letters being distinct numbers; any finite alphabet can be given such values. The *sum* of a word $w=a_1\cdots a_n\in\Gamma^*$ is $\Sigma(w)=a_1+\cdots+a_n$, with $\Sigma(\varepsilon)=0$, and $w$ is a *zero-sum word* if $\Sigma(w)=0$. The *prefix sum word* of $w$ is the word $\mathrm{psw}(w)=b_1\cdots b_n$ over $\mathbb{R}$ with $b_i=\Sigma(a_1\cdots a_i)$, and for $r\in\mathbb{R}$, $\mathrm{psw}_r(w)$ is the word $(b_1+r)\cdots(b_n+r)$. For a nonempty word $u$ over $\mathbb{R}$, $\max(u)$ and $\min(u)$ are its largest and smallest letters.

## Remarks

The source's claims beyond the statement above. Saarela notes that, for nonempty $w$, $\max(\mathrm{psw}_r(w))=\max(\mathrm{psw}(w))+r$ and $\min(\mathrm{psw}_r(w))=\min(\mathrm{psw}(w))+r$, and that for words $w_1,\dots,w_k$ over $\Gamma$

$$
\mathrm{psw}(w_1\cdots w_k)=\prod_{i=1}^{k}\mathrm{psw}_{\Sigma(w_1\cdots w_{i-1})}(w_i),
$$

the product denoting concatenation, so that $\mathrm{psw}(w^k)=\mathrm{psw}(w)^k$ when $w$ is a zero-sum word (Section 3).

## Depends on

None.

## Proof depends on

None.

## Sources

- Aleksi Saarela, *Studying word equations by a method of weighted frequencies*, Fundamenta Informaticae 162(2–3) (2018), 223–235, https://doi.org/10.3233/FI-2018-1722; read in the author's copy, https://amsaar.gitlab.io/articles/sa18fi.pdf (Section 3: sums, zero-sum words, prefix sum words and their product formulas, and the notation max and min).
