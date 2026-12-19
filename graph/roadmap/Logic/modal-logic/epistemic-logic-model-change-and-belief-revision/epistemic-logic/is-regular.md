# Regular Kripke structure

A parameterized Kripke structure with states $S$ and atomic
propositions $AP$ is regular if there are a finite alphabet $\Gamma$, an injective map sending each
state $s$ to a word $w(s) \in \Gamma^*$ and a labelling $\lambda : \Gamma \to 2^{AP}$ such that the
size of $s$ is the length of $w(s)$, the propositions of agent $i$ true at $s$ are those of
$\lambda(w(s)_i)$, and the language of the convolutions
$w(s) \otimes V(i, |s|) \otimes w(t)$ over all $s \to_i t$, the words of the triples
$(w(s)_k, [k = i], w(t)_k)$ for $k < |s|$, is regular.

## Sources

- introduced here, for the regular Kripke structures of D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262, Definition 3.6 (numbering of arXiv:2102.04361v3, the version read), which take there the labels of agent $i$ at $s$ from the state $s_i$ of length one, $L_i(s) = L_0(s_i)$.
