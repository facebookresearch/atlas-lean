# CFHG

A context-free hypergrammar (CFHG) over the alphabet `T`: a finite set of
word variables `Fin k`, a quantification condition `quants` (`true` reads
`∃`, `false` reads `∀`), and an underlying context-free grammar `hat` over
the tuple alphabet of assignments `Fin k → Option T` (a letter or padding for
each variable; `none` is the padding symbol `#`, hence not in `T`).
