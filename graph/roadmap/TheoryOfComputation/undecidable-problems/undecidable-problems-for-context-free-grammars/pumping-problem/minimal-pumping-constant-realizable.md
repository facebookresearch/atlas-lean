# A regular language realizing any minimal context-free pumping constant

For every integer $p \ge 2$, there is a regular language $T_p \subseteq \{a, b\}^*$ whose minimal
constant for [the context-free pumping
lemma](../../../context-free-languages/closure-and-pumping/pumping-lemma-for-context-free-languages/pumping.md)
equals $p$: every $z \in T_p$ with $|z| \ge p$ admits a pumpable decomposition with constant $p$,
and some $z \in T_p$ admits none with any smaller constant.

## Depends on

- [Pumping lemma for context-free languages](../../../context-free-languages/closure-and-pumping/pumping-lemma-for-context-free-languages/pumping.md)

## Sources

- H. Gruber, M. Holzer and C. Rauch, "The pumping lemma for context-free languages is
  undecidable", in *Developments in Language Theory (DLT 2024)*, Lecture Notes in Computer
  Science 14791, Springer, 2024, pp. 141–155, doi:10.1007/978-3-031-66159-4_11; read in the
  authors' copy at <http://www.hermann-gruber.com/pdf/dlt-2024.pdf>: the proof of Theorem 11
  (p. 10), "Let $p \ge 2$ and $T_p \subseteq \{a, b\}^*$ be a regular language satisfying
  $\mathrm{mpcf}(T_p) = p$," which introduces and uses such a language.
