# Reduction

The step reduction built from a cascade adversary A. Its coins are A's coins r, a guessed step i
and a vector u of b-bit strings, with (i, u) uniform and independent of r. It commits to u (ν₂ (i +
1)) ‖ m_{i+1}, where m_{i+1} is block i + 1 of A's committed target, so its committed target is
independent of the key. After receiving the key, it programs the masks (programMasks), calls the
cascade adversary once on the key and the programmed masks, and outputs the compression input of the
answer x' at the guessed step, (h'ᵢ ⊕ κ (ν₂ (i + 1))) ‖ m'_{i+1}.
