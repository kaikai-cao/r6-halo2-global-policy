param(
    [Parameter(Mandatory = $true)][int]$TargetPid,
    [Parameter(Mandatory = $true)][string]$OutFile
)

"epoch_ms,working_set_mb,private_usage_mb,pid" | Set-Content -Path $OutFile -Encoding utf8
try {
    $p = Get-Process -Id $TargetPid -ErrorAction Stop
    while (-not $p.HasExited) {
        $p.Refresh()
        $ts = [DateTimeOffset]::UtcNow.ToUnixTimeMilliseconds()
        $ws = [math]::Round($p.WorkingSet64 / 1MB, 3)
        $priv = [math]::Round($p.PrivateMemorySize64 / 1MB, 3)
        "$ts,$ws,$priv,$TargetPid" | Add-Content -Path $OutFile -Encoding utf8
        Start-Sleep -Milliseconds 250
    }
} catch {
    "ERROR,$($_.Exception.Message)" | Add-Content -Path $OutFile -Encoding utf8
}
