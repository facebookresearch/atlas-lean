# TCRAlgorithm

A uniform two-stage PPT algorithm. The first stage receives the unary parameter and its
random tape, and returns a commitment and saved state. The second stage receives the key as
well. Presampling the whole tape permits both stages to share randomness; the saved state
can include the position of the next unused random bit.
