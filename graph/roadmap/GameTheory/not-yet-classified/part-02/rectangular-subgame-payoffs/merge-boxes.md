# Merging rectangular continuation sets gives a union of rectangles

For nonempty child
boxes $[l_k,h_k]$, the mover's payoff must exceed or equal all mover lower endpoints. For some
ordered pair $(a,b)$ it must not exceed either corresponding upper endpoint, while the other
payoff ranges from $l_a$ to $h_b$ in that coordinate. Each pair thus contributes one box,
possibly empty. Repeated indices encode deterministic play; distinct indices allow mixing.

## Sources

- Littman et al., [DIMACS TR 2006-14](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/2006/2006-14.pdf), July 2006, §2, equation (3) (choice between two continuations and mixing at a tie). The endpoint formula for an arbitrary finite family is proved here.
