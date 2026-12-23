# Cryptographic Timestamp Proof — paper_laughlin-fqhe-disordered-continuum (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_laughlin-fqhe-disordered-continuum (v2)`
- **Proof Package Generated:** `2026-12-23 03:43:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8e217b29dc4cdc7d1dee0daff90b7c7a31d416413cc0655acbbc165bd8f225b9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:43:10 UTC** (signed by DigiCert, serial `0xF1DB392F76CD82EE66B45AB2587C3E00`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:43 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `laughlin_fqhe_disordered_continuum_v2_frozen.pdf` | 729,517 | `1febceb2ae69fa7f70f89dd5e4d17d1dfe934f1f49704e2423d2f5deb812ef9a` |
| `laughlin_fqhe_disordered_continuum_v2.tex` | 182,419 | `427097d78a657a2780eb78c1591de4b8b26ed54512746101167f81f0b1688ad7` |
| `laughlin_fqhe_disordered_continuum_v2_source.zip` | 54,924 | `7ede6e96c1aaeb4bf021683a5f8165cc520e426f5c0b98cea575a0dae9e3b4d9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8e217b29dc4cdc7d1dee0daff90b7c7a31d416413cc0655acbbc165bd8f225b9`) at **`2026-12-23 03:43:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `laughlin_fqhe_disordered_continuum_v2_frozen.pdf.tsr` certifies `laughlin_fqhe_disordered_continuum_v2_frozen.pdf` (SHA-256 `1febceb2ae69fa7f70f89dd5e4d17d1dfe934f1f49704e2423d2f5deb812ef9a`) at **`2026-12-23 03:43:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8e217b29dc4cdc7d1dee0daff90b7c7a31d416413cc0655acbbc165bd8f225b9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:43 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `laughlin_fqhe_disordered_continuum_v2_frozen.pdf.ots` certifies `laughlin_fqhe_disordered_continuum_v2_frozen.pdf` (SHA-256 `1febceb2ae69fa7f70f89dd5e4d17d1dfe934f1f49704e2423d2f5deb812ef9a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:43 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550903
- **GitHub:** https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550903`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `laughlin_fqhe_disordered_continuum_v2_frozen.pdf` and `laughlin_fqhe_disordered_continuum_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
