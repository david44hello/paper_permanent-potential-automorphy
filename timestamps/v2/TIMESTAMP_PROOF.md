# Cryptographic Timestamp Proof — paper_permanent-potential-automorphy (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_permanent-potential-automorphy (v2)`
- **Proof Package Generated:** `2026-12-23 09:07:42 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `54defe2b408e8292a732b8d68d5dd88c5bbbcb9881858a69f1c15d7f6f0854d9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:07:40 UTC** (signed by DigiCert, serial `0xD6C990E36C57256CEABB0A57DD1DC4B2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:07 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `perm_automorphy_v2_frozen.pdf` | 829,347 | `01798a9ce66d88fd65717563119396b7fd4c6c2bc95ff5aeed1356ff2c9250ab` |
| `perm_automorphy_v2.tex` | 124,391 | `406a338095742e20e5155b90eddf3b1a7be232e9b7f85767795dde647e5969d2` |
| `perm_automorphy_v2_source.zip` | 116,865 | `3bab6491c9b4f46bff54fe984e72e45bd1f66c81b346f6c80c42c39bf005712b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `54defe2b408e8292a732b8d68d5dd88c5bbbcb9881858a69f1c15d7f6f0854d9`) at **`2026-12-23 09:07:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `perm_automorphy_v2_frozen.pdf.tsr` certifies `perm_automorphy_v2_frozen.pdf` (SHA-256 `01798a9ce66d88fd65717563119396b7fd4c6c2bc95ff5aeed1356ff2c9250ab`) at **`2026-12-23 09:07:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `54defe2b408e8292a732b8d68d5dd88c5bbbcb9881858a69f1c15d7f6f0854d9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:07 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `perm_automorphy_v2_frozen.pdf.ots` certifies `perm_automorphy_v2_frozen.pdf` (SHA-256 `01798a9ce66d88fd65717563119396b7fd4c6c2bc95ff5aeed1356ff2c9250ab`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:07 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25558623
- **GitHub:** https://github.com/david44hello/paper_permanent-potential-automorphy/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25558623`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_permanent-potential-automorphy/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_permanent-potential-automorphy`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_permanent-potential-automorphy (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `perm_automorphy_v2_frozen.pdf` and `perm_automorphy_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
