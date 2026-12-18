# Walk neighborhood

`inNeighborhood G r u x` holds when a port walk of exactly `r` steps
from `u` ends at `x`: `∃ w : Fin r → Fin d, walkEnd G r u w = x`.
