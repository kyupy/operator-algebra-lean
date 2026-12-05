# Publication checklist

**Zenodo** is the versioned, citable archive. **GitHub** is the reading and navigation layer. The author name is **kyupy**.

## Prepare the result

- State the exact theorem and hypotheses. Check its interpretation against the Lean definitions and distinguish any informal corollaries.
- Check the same final declaration in Lean and an independently implemented kernel. Record source and dependency pins, exact commands, axiom dependencies, and checksums. Do not confuse an audited supporting lemma with the theorem itself.
- Write a short English proof guide that explains the key argument, how mathematical definitions map to Lean, where the result fits into existing work, and its scope.

## GitHub, then Zenodo

1. Publish the approved individual result repository. Put a concise theorem summary first, followed by links to the proof guide, exact theorem, verification, reproduction, and citation. Use the version DOI when available.
2. Publish an open software record on Zenodo with the applicable license. Attach the proof guide, theorem, and verification as **separate** Markdown files outside the ZIP. Include an individual JSON catalog or source manifest where applicable. Include the full verified source, pinned dependencies, reproduction instructions, citation metadata, license, and SHA-256 manifest in the ZIP.
3. Keep the Zenodo description focused on the theorem and its scope. Link the GitHub repository in the metadata and use a related-work link when it adds a useful relationship. State workflow provenance or limits on priority compactly and accurately; follow any venue disclosure policy.
4. Verify the public record and the standalone previews. Put the exact version DOI in the individual README and About website, in this hub’s README and catalog, and on the public profile for featured standalone results. Test the links in both directions.

The release archive is the reference for reproducing a result. Make a new version for substantive changes to the proof or validated source; keep technical fixes to reading links separate where possible.
