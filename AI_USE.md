# Contributions and use of AI

**Tensor rank of polynomial multiplication with eleven output coefficients over the two smallest fields**  
Research preprint by Joshua Nunley, version 0.1.0

Joshua Nunley directed the research program, selected priorities, requested formal verification and authorized release under his name. The mathematical and editorial work involved extensive use of OpenAI Codex. The AI contribution extended to the substance of the research.

## Work performed with AI

AI work included searching for bilinear formulas, deriving the lower bounds and coverage arguments, writing the direct and hyperplane search implementations, running the computations, developing the Lean proofs and identifying the two remaining computational dependencies. Different programs here share a development history. Agreement does not exclude common errors.

Codex also prepared the manuscript, checked references, selected proof files and prepared the scripts, metadata and repository. The release workflow used fresh-context Codex reviewers to read the package apart from its development conversation. These checks may share errors with the original model. They do not constitute independent peer review.

The release preparation used GPT-6 through OpenAI Codex. The complete model and version history of earlier sessions is unavailable. No claim is made that the named author has independently verified every argument, line of code or attribution.

## What to verify

Lean proves all twelve upper bounds and ten exact minima. The two binary lower bounds marked with a star rely on the coverage arguments in Sections 6 through 8 and executable finite searches. The Lean equivalence in Table.lean isolates both remaining exclusions. Neither exclusion is a Lean theorem.

Lean checks formal statements relative to definitions and dependencies. Readers should compare those definitions with the intended mathematical question. Automation cannot certify novelty, bibliographic completeness or the absence of modeling mistakes. Please report corrections against a specific version and identify the relevant theorem or passage.

## Review record for v0.1.0

A fresh-context Codex reviewer compared the bilinear model, proof statements, upper identities, catalogue and coverage arguments for the programs. The review caught a typesetting error in Section 3 where two coefficient extractions had lost their arguments. It also prompted clarification of the square intervals and the allowed range in the completion argument. The native exclusions remain outside the Lean kernel. The reviewer did not independently rerun the full searches or establish priority.

The release preparation included a clean compilation of 105 local Lean modules, with 254 printed axiom reports. See [the replay log](evidence/lean.log). This compilation was a separate step from the AI review.
