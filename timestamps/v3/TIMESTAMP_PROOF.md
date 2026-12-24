# Cryptographic Timestamp Proof — paper_laughlin-fqhe-disordered-continuum (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_laughlin-fqhe-disordered-continuum (v3)`
- **Proof Package Generated:** `2026-12-24 04:32:56 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ec041a7e0057a01795fb4486a69f6b9cbfed51b8375ba6f17f3fbe7f54f968e9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:32:49 UTC** (signed by DigiCert, serial `0xC27C430A889CC0CD8E07F0112334896C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:32 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `laughlin_fqhe_disordered_continuum_v3.pdf` | 724,518 | `953d44858b7836e0272a6c319d881ec3e1480df125db3be80fd7818eb755a895` |
| `laughlin_fqhe_disordered_continuum_v3.tex` | 182,507 | `5a1363296920af9803f77d5dd90ea9b32572c282c75d25703bb255c249749f33` |
| `laughlin_fqhe_disordered_continuum_v3_source.zip` | 54,928 | `0f67d4c33c11c8ff4c455470860e1a545e435cef0d80e6771bea3d4c00112378` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ec041a7e0057a01795fb4486a69f6b9cbfed51b8375ba6f17f3fbe7f54f968e9`) at **`2026-12-24 04:32:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `laughlin_fqhe_disordered_continuum_v3.pdf.tsr` certifies `laughlin_fqhe_disordered_continuum_v3.pdf` (SHA-256 `953d44858b7836e0272a6c319d881ec3e1480df125db3be80fd7818eb755a895`) at **`2026-12-24 04:32:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ec041a7e0057a01795fb4486a69f6b9cbfed51b8375ba6f17f3fbe7f54f968e9`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `laughlin_fqhe_disordered_continuum_v3.pdf.ots` certifies `laughlin_fqhe_disordered_continuum_v3.pdf` (SHA-256 `953d44858b7836e0272a6c319d881ec3e1480df125db3be80fd7818eb755a895`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25581557
- **GitHub:** https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25581557`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_laughlin-fqhe-disordered-continuum`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_laughlin-fqhe-disordered-continuum (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `laughlin_fqhe_disordered_continuum_v3.pdf` and `laughlin_fqhe_disordered_continuum_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
