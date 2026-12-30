# Finite εE-invalidity is finite εF-satisfiability of the negation

**Lemma (from Yang, Definitions 2.1.1(5c) and 2.2.1, restricted to finite models).** Fix $\epsilon\in[0,1]$ and a first-order language $\mathcal L$ with countable signature, possibly with equality. In an [$\epsilon$-model](epsilon-model.md), $\epsilon$E-truth means [$\epsilon$-truth](epsilon-truth.md). A sentence $\psi$ is $\epsilon$F-true in that model if its syntactic negation $\neg\psi$ is not $\epsilon$E-true there. An $\mathcal L$-sentence $\varphi$ is not [finitely $\epsilon$E-valid](finite-epsilon-validity.md) if and only if $\neg\varphi$ is finitely $\epsilon$F-satisfiable, meaning that it is $\epsilon$F-true in some finite $\epsilon$-model.

**Proof.** In any finite $\epsilon$-model, the defining clause for $\epsilon$F-truth says that $\neg\varphi$ is $\epsilon$F-true exactly when $\neg\neg\varphi$ is not $\epsilon$E-true. The double-negation clause for $\epsilon$E-truth says that $\neg\neg\varphi$ is $\epsilon$E-true exactly when $\varphi$ is $\epsilon$E-true. Thus the finite models in which $\neg\varphi$ is $\epsilon$F-true are exactly the finite countermodels to $\varphi$ in $\epsilon$E-logic. Existence of such a model is precisely failure of finite $\epsilon$E-validity.

## Depends on

- [ε-truth in a structure with a probability measure](epsilon-truth.md)
- [ε-models](epsilon-model.md)
- [Finite ε-validity](finite-epsilon-validity.md)

## Sources

- G. Yang, “Computability of validity and satisfiability in probability logics over finite and countable models,” *Journal of Applied Non-Classical Logics* 25(4), pp. 324–372, 2015, doi:[10.1080/11663081.2016.1139967](https://doi.org/10.1080/11663081.2016.1139967). Numbering refers to [arXiv:1410.3059v2](https://arxiv.org/abs/1410.3059v2), Definition 2.1.1(5c) (double negation), Definition 2.2.1 ($\epsilon$F-truth), and §2.2 (common model class).
