# BAFAs are the blind private alternating automata

Certificate BAFAs and
realtime private alternating finite automata whose
universal part only hands over one fixed existential state recognize exactly
the same languages: every certificate BAFA has a blind PAFA recognizing its
language, and every blind PAFA has a certificate BAFA recognizing its language.
The input alphabet is unchanged; state and certificate alphabet sizes may
change. Finite sets are represented by `Fin`, and initial states ensure both
state sets are nonempty. Acceptance requires consuming the right end-marker;
stuck branches reject. In a blind PAFA the shared strategy is a sequence of
legal existential choices indexed only by communication count. Only finitely
many choices are used on any finite realtime input.

## Sources

- H. Gökalp Demirci, M. Hirvensalo, K. Reinhardt, A. C. Cem Say and A. Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", Logical Methods in Computer Science 15(3), paper 22 (2019), Section 3, the two definitions of BAFAs (arXiv:1407.0334v5 numbering), doi:10.23638/LMCS-15(3:22)2019.
