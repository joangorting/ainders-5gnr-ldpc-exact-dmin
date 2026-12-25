# Authors

## Human Author

- **Anders Houlberg** — Research Lead, Ainders Math Lab, Copenhagen, Denmark (`ORCID: 0009-0001-5943-3957`)

## AI-Assisted Research & Verification Disclosure

This work was conducted by Anders Houlberg (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow powered by commercial frontier language models from Google, OpenAI, and Anthropic, covering literature analysis, search-heuristic engineering, Lean 4 formalization, code synthesis, and independent multi-model adversarial review. Within the explicit per-instance coverage matrix of this release (Table 5 of the manuscript), structural theorems and explicit codeword witnesses are formally checked in Lean 4 across three independent kernel implementations; unpunctured BG1 E[4] (all eight Z_max plus Z in {48, 96, 192}), BG1 S_7, BG1 E[6] (Z=384), and BG2 E[4, 6, 7] lower-bound exclusions are independently cross-checked across multiple deterministic provers (including machine-checked LRAT proofs where listed in Table 5); small-lift BG1 E[4] and C'(E[4]) (Z in {3, 6, 12, 24}), punctured H', and BG2 E[8] lower-bound exclusions are certified by our deterministic C++17 solver and Layer 3 auditor (supplemented by Z=3 MacWilliams enumeration and native self-tests); and the Z=24 cyclic-orbit enumeration is independently reproduced computationally. The human author takes full responsibility for the release.
